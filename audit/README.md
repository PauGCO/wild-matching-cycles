# Fidelidad del enunciado

La prueba reducida y la versión 1.0.0 tienen las mismas definiciones públicas y la misma conclusión. Los scripts de esta carpeta permiten aislarlas del resto del desarrollo. El control de huellas de la versión 1.0.0 requiere una copia de aquella versión, no la carpeta de la candidata.

## Repetir la prueba aislada

Usa Lean 4.28.0, g++ con C++17 y Python 3.10 o posterior en Linux. Desde la carpeta audit, ejecuta `sh run.sh`. El script copia únicamente el código necesario a un directorio temporal, compila los módulos locales desde cero, regenera los recuentos y los compara con `counts.csv`. El recuento clásico para ocho vértices necesita aproximadamente 256 MiB de memoria para la tabla. No hace falta Mathlib, red ni el repositorio completo.

Para una revisión a ciegas basta leer **Statement.lean** y la definición de la página 2 de [Crawford et al.](https://arxiv.org/pdf/2612.40025). La sección 4 comienza en la página 13. El artículo enuncia una cota general en el teorema 4.1. La fórmula exacta de este proyecto amplía ese resultado.

## Qué comprueba cada archivo

- **Statement.lean** importa únicamente Init. Contiene las definiciones de la versión publicada y, como comentario, la cabecera literal del teorema. La proposición activa `Claim` cuantifica las mismas variables e hipótesis. No se postula como axioma.
- **ThreeColours.lean** modela las aristas mediante etiquetas simétricas. El valor en la diagonal se ignora. Cada ciclo se describe con pasos consecutivos y un paso separado del último vértice al primero. La demostración traduce el predicado de copia, las coloraciones válidas en ambos sentidos y la propiedad de mínimo para todo orden.
- **Count.lean** cuenta cada arista comodín una vez, en su extremo menor. Prueba que, con simetría y disjunción de las aristas comodín, a lo sumo un vértice queda libre si y solo si el número de aristas comodín es la parte entera de n/2. El teorema `final_equivalence` identifica la proposición publicada con la formulación por tres etiquetas y cardinalidad explícita.
- **CheckNumbers.lean** comprueba la coincidencia numérica para todo 3 ≤ s ≤ t y contrasta 36 valores de la columna de ciclos de [Radziszowski, tabla Va, p. 26](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf#page=26). Usa la fórmula clásica como expresión aritmética. No formaliza el teorema clásico.
- **EdgeCheck.cpp** genera conjuntos de aristas no dirigidas. Los ciclos son subgrafos conexos 2-regulares en sus vértices incidentes. Se comprueba su número contra n! / ((n−k)! 2k). Para cada subconjunto de aristas ordinarias rojas, una tabla registra qué longitudes admite. El complemento da las aristas azules. Las comodín, cuando existen, están disponibles para ambos colores. Dos pruebas adicionales comprueban testigos en cuatro y siete vértices.
- **compare.py** compara los resultados brutos con las dos fórmulas para cada n de 0 a 8 y cada par 3 ≤ s ≤ t ≤ 8. En el modelo con comodines se fija un emparejamiento máximo por orden. Cualquier otro se obtiene renombrando los vértices. El campo `avoiding` cuenta coloraciones etiquetadas que evitan ambos ciclos para ese emparejamiento. Las filas de distintos pares reutilizan las mismas coloraciones.

## Vínculo opcional con la versión publicada

[GitHub v1.0.0](https://github.com/PauGCO/wild-matching-cycles/tree/v1.0.0) · [Zenodo](https://doi.org/10.5281/zenodo.25685676)

Ejecuta `python3 check-source.py /ruta/al/repositorio` para comparar el texto y las huellas SHA-256 de los archivos que fijan el enunciado y la comparación clásica.

Si ya conservas los módulos compilados, ejecuta `LEAN_PATH=/ruta/absoluta/a/los/olean sh connect.sh`. Este paso sustituye las definiciones aisladas por el módulo real FormulaXVII y exige que el teorema cargado tenga el tipo de Claim y que de él se deduzca Target. Admite también los módulos reducidos, sin ningún Statement.olean de este paquete en la ruta de búsqueda. La ejecución aislada por sí sola demuestra equivalencia entre enunciados, independientemente de que sean verdaderos.

## Comprobaciones a mano

En los tres ejemplos basta construir una coloración que evite ambos ciclos en N−1. Se puede reducir sucesivamente el orden quitando el vértice libre si el orden es impar, o un extremo de una pareja si es par. El emparejamiento restante sigue siendo máximo y borrar vértices no crea ciclos.

**(3,3).** En cuatro vértices toma dos parejas comodín y alterna rojo y azul en el cuadrado de las cuatro aristas entre parejas. Todo triángulo usa ambos colores ordinarios. En cinco vértices, si no hay triángulo, desde cualquier vértice externo a una pareja las dos aristas a esa pareja deben tener colores distintos. Denota las parejas por aa′ y bb′ y el vértice libre por x. Elige a y b de modo que xa y xb sean rojas. Entonces ab es azul, ab′ y a′b son rojas y a′b′ es azul. El triángulo xa′b′ es azul, contradicción.

**(4,6).** En seis vértices, toma un centro y cinco hojas. Las aristas del centro son rojas y las internas de las hojas azules, salvo tres comodines disjuntos, uno incidente al centro. En azul el centro tiene grado uno. En rojo las hojas inducen solo un emparejamiento, así que no hay camino de dos aristas entre hojas para completar un ciclo rojo de longitud cuatro con el centro. En siete vértices la cota superior se deduce del valor clásico 7.

### Testigo explícito para (6,6)

Usamos la misma numeración que en `K7.lean` y `EdgeCheck.cpp`. Sean $A=\{0,1,2,3,4\}$, $B=\{5,6\}$ y $M=\{06,15,24\}$. Queda libre el 3. Las tres aristas de $M$ están disponibles en ambos colores. Las demás aristas de $A$ son rojas y las demás aristas del grafo son azules.

- **Rojo.** Los vértices 5 y 6 tienen grado rojo uno, por los comodines 15 y 06. Un ciclo rojo debe quedar en $A$, donde solo hay cinco vértices.
- **Azul.** Cada vértice de $B$ que aparezca en un ciclo cubre dos aristas del ciclo. En conjunto pueden cubrir como máximo cuatro aristas distintas, incluso contando 15 y 06 como azules. Si se usa 56, se cubren a lo sumo tres. Por tanto, en un ciclo azul de seis vértices harían falta al menos dos aristas distintas internas a $A$. La única disponible en azul es 24.

El certificado `SevenWitness.witness` verifica la legalidad y las dos exclusiones con la definición real de ciclo. El mismo recuento por enumeración da 48 coloraciones evitantes para un emparejamiento etiquetado fijo en siete vértices y ninguna en ocho. No se cuentan clases de isomorfismo. El ejemplo de siete vértices por sí solo demuestra la cota inferior. El teorema general da la superior.

En las dos últimas cotas superiores se puede asignar a cada comodín un color ordinario arbitrario y aplicar el teorema clásico. El ciclo hallado sigue siendo válido al restaurar los comodines. Los recuentos comprueban también esas cotas sin recurrir al teorema clásico.

## Comprobación del enunciado activo

Desde la raíz, `python3 checks/boundary.py` compara la definición activa de `Claim` con el tipo de `WildCycles.Finish.finite`. La firma comentada de `Statement.lean` solo se conserva como referencia histórica. El script también contrasta las huellas SHA-256 de los cuatro archivos que contienen el modelo, la fórmula y los enunciados de revisión con las de v2.0.1.

Las pruebas de `python3 checks/test_boundary.py` modifican copias temporales. Cambian el valor para dos triángulos de 5 a 4 en `Claim`, en el teorema y en ambos a la vez. Otra prueba excluye los triángulos de la definición de ciclo. El comando `bash verify.sh` ejecuta estas pruebas y comprueba por separado en Lean que el teorema tiene el tipo de `Claim`.

## Controles negativos opcionales

Ejecuta `python3 negative.py`. En directorios temporales se comprueba que la traducción funciona con el original y deja de compilar al introducir por separado cuatro alteraciones que sí compilan por sí solas. Se excluyen los triángulos, se elimina el cierre, se permite que el vértice cero quede fuera de la condición de cobertura o se exigen ambos ciclos simultáneamente. Es una prueba de sensibilidad de esta traducción. Un fallo de compilación por sí solo no demuestra la inequivalencia matemática de dos enunciados.

## Emparejamiento fijado por adelantado

El archivo `FixedMatching.lean` define un emparejamiento máximo M sin mencionar las aristas de color. La prueba `normal` coloca las parejas consecutivamente mediante transposiciones y conserva una inversa en cada paso. `prescribed` transporta una coloración por la permutación resultante. Al ejecutar `connect.sh`, el teorema `anyMaximum` aplica este resultado a la fórmula completa y da la cota inferior para todo emparejamiento máximo M elegido de antemano.

El archivo `K7.lean` importa la definición real de grafo finito. Para comprobar también esos dos resultados con el árbol completo, ejecuta `bash verify.sh` en la raíz.
