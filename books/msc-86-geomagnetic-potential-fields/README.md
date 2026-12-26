# 球壳地磁势的数学

无源球壳中的磁场可以由调和势描述。但在一个球面上只观测径向分量，不能直接区分内部和外部的势贡献。两种径向形状对半径的依赖不同，第二个球面可以用来分离它们。即使已知只有内源型，从较大球面向内延拓时仍需处理高阶误差。

本册以同心球壳和合成球谐模式为对象，读者需掌握多变量微积分、散度与 Stokes 定理、常系数常微分方程和内积空间。相邻的静磁先修可见《数学电磁学》第六章，球谐的旋转结构可见《李群与李代数》第十五章。本册直接使用单位球面的谱基，并证明所需的径向反解与谱误差界。对应 MSC2020 的 86A25。 [分类原表](https://msc2020.org/MSC_2020.pdf#page=206)

## 正文

1. [无源球壳、总磁通与偶极场](01_source_free_shell_flux_and_dipole.md)
2. [球谐分离与两个径向分支](02_spherical_harmonics_and_source_separation.md)
3. [球面上延、下延与谱截断](03_upward_downward_continuation_and_truncation.md)

[习题解答](SOLUTIONS.md)

## 来源

- Catherine Constable 的加州大学圣迭戈分校 SIO 229 讲义，*Gauss’ Theory of the Main Field*，适用于第二章的内、外源型径向依赖和单球面全向量分离。正文的双半径反解、合成例题与误差界自行推导。 [课程讲义第 2–3 页](https://igppweb.ucsd.edu/~cathy/Classes/SIO229/lecture_g4.pdf#page=2)
- Q. T. Le Gia，*Approximation of Parabolic PDEs on Spheres Using Collocation Method*，*Advances in Computational Mathematics* 22，2005，377–397 页。第 2 节给出本册使用的球谐基完备性、正交性与 Laplace–Beltrami 谱。 [作者公开稿第 2 节](https://web.maths.unsw.edu.au/~qlegia/LG_ACM05.pdf#page=2)

## 许可

本册采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
