# #h-16cbc8dc4700a905 水平集的局部坐标

设 $U\subseteq\mathbb R^d$ 开，$d\ge2$，$f:U\to\mathbb R$ 为 $C^1$。写 $\Sigma_t=f^{-1}(\{t\})$，称为水平 $t$ 的水平集。记

引理 #h-20fdd6c81bd25fd1（水平集的局部坐标）：在 $R_f$ 的任一点附近，可重排坐标为 $x=(x',x_d)$，其中 $x'\in\mathbb R^{d-1}$，使 $\partial_d f\ne0$。在适当邻域 $V$ 上，
$$
x\longmapsto (x',f(x))
$$
是到某个开集 $W\subseteq\mathbb R^{d-1}\times\mathbb R$ 的 $C^1$ 微分同胚，逆映射可写成 $\Psi(y,t)=(y,\phi(y,t))$。它满足
$$
|\det D\Psi(y,t)|=\frac1{|\partial_d f(\Psi(y,t))|},
\qquad
\sqrt{1+|\nabla_y\phi(y,t)|^2}
=\frac{|\nabla f(\Psi(y,t))|}{|\partial_d f(\Psi(y,t))|}.
\tag{9.1}
$$

**证明。** 原映射的雅可比矩阵由左上角单位矩阵、右上角零列及最后一行 $Df$ 组成，行列式为 $\partial_d f$，所以可用逆函数定理。逆映射的前 $d-1$ 坐标仍为 $y$。对 $f(y,\phi(y,t))=t$ 分别按 $t$ 与 $y$ 求导，
$$
\partial_t\phi=\frac{1}{\partial_d f(\Psi)},\qquad
\nabla_y\phi=-\frac{\nabla_{x'} f(\Psi)}{\partial_d f(\Psi)}.
$$
由 $D\Psi$ 的分块形式，第一项给出体积换元的倍率；第二项配上第八章的标量图面积项，即得（9.1）。
