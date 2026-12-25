# 第一百一十二章　矩坐标中的 Abreu 标量曲率公式

在环面对称 Kähler 几何中，Legendre 变换不仅能把测地线直线化，还能简化标量曲率的表达。通常标量曲率是复 Hessian 行列式的对数经过两次混合导数再收缩；改用矩坐标后，它恰好等于对偶 Hessian 逆矩阵的双重散度。这个公式称为 Abreu 公式。下面从 Hessian 的三阶导数对称性直接推导，并计算射影单纯形上的常标量曲率，展示方程的实凸几何结构。

## 112.1　对数坐标中的曲率

沿用第一百一十章的对数坐标 $x_j=\log|z_j|^2$，严格正实 Hessian $H=(\phi_{ij})>0$，以及环面对称势 $\Phi(z)=\phi(x(z))$。复度量矩阵 $G$ 的元素为 $G_{i\bar j}=H_{ij}/(z_i\bar z_j)$。其行列式满足
$$
              \log\det G=\log\det H-\sum_{j=1}^n x_j.
$$
因每个 $x_j$ 在 $\mathbb C^*$ 坐标域中 pluriharmonic，$\mathcal D\log\det G=\mathcal D\log\det H$。按照 (108.1) 和 (108.4) 使用的 Ricci、复迹归一化，标量曲率 $S=-\operatorname{tr}(G^{-1}(\partial\bar\partial\log\det G))$。对数坐标的合同变换因子会在取迹时抵消，故
$$
                      S=-\sum_{j,k}(H^{-1})_{jk}\,
                                      \partial_{x_j}\partial_{x_k}\log\det H .
\tag{112.1}
$$
这是四阶非线性方程：$H$ 本身已是 $\phi$ 的二阶导数，$\log\det H$ 再取两次导数。下面改用矩坐标将这部分组合成一个散度表达。

## 112.2　Hessian 逆与双重散度

记 $y=\nabla_x\phi$，在开像 $Y$ 上令 $x=x(y)$ 为光滑逆映射。设 $U(y)$ 为第一百一十一章的 Legendre 对偶势，$K(y)=D_y^2U(y)=H(x(y))^{-1}$。写 $K^{ij}(y)$ 为 $K^{-1}$ 的矩阵元，故它等于 $H_{ij}(x(y))$。

由 $\partial x_k/\partial y_i=(H^{-1})_{ki}$，链式法则给
$$
       \sum_i\partial_{y_i}K^{ij}
         =\sum_{i,k}(H^{-1})_{ki}\,\partial_{x_k}H_{ij}.
$$
因为 $H$ 是 Hessian，光滑性使三阶导数对称，$\partial_{x_k}H_{ij}=\partial_{x_j}H_{ik}$。所以右侧是迹
$$
           \sum_{i,k}(H^{-1})_{ki}\partial_{x_j}H_{ik}
                     =\partial_{x_j}\log\det H .
\tag{112.2}
$$
最后等号是矩阵的行列式微分。再对 $y_j$ 求导并求和，得到
$$
          \sum_{i,j}\partial_{y_j}\partial_{y_i}K^{ij}
               =\sum_{j,k}(H^{-1})_{kj}
                             \partial_{x_k}\partial_{x_j}\log\det H .
$$
与 (112.1) 比较即得 **Abreu 标量曲率公式**：
$$
                        \boxed{\displaystyle
                    S(y)=-\sum_{i,j}\partial_{y_i}\partial_{y_j}K^{ij}(y)} .
\tag{112.3}
$$
它仍然对对偶势 $U$ 非线性，因为 $K^{ij}$ 是 Hessian 逆矩阵的元素；但若把逆 Hessian 当作未知矩阵场，标量曲率本身就是它的线性散度组合。同时要注意并非任意一个正定矩阵场都能被任意指定为 $K^{-1}$：它的逆必须来自一个实 Hessian，并且在紧化模型中还需满足相应边界条件。

## 112.3　射影空间的标量曲率与一维模型

第一百一十章中射影单纯形的逆 Hessian 已明确为
$$
                         K^{ij}=y_i\delta_{ij}-y_iy_j.
$$
对于 $i=j$，$\partial_{y_i}^2 K^{ii}=-2$；对于 $i\ne j$，$\partial_{y_i}\partial_{y_j}K^{ij}=-1$。按 (112.3) 求和（有序的异指标共有 $n(n-1)$ 对），得
$$
                              S=2n+n(n-1)=n(n+1),
$$
与 Fubini–Study 度量满足 $\rho=(n+1)\omega$ 所对应的第107章复迹归一化一致。

若 Fubini–Study 势乘 $a>0$，则矩坐标像缩放为 $aY$，令新坐标 $p=ay$，新逆 Hessian 为
$$
                     \tilde K^{ij}(p)=p_i\delta_{ij}-\frac{p_ip_j}{a}.
$$
故 $\tilde S=n(n+1)/a$，也符合 Ricci 形式不随恒常缩放变化，而对它的度量迹除以 $a$ 这一事实。

在复一维，设 $\xi(x)=\phi''(x)>0$，矩坐标 $y=\phi'(x)$，把 $\xi$ 看成 $y$ 的函数（用梯度逆），则 $K=U''(y)=1/\xi(y)$，(112.3) 简化为
$$
                              S(y)=-\frac{d^2}{dy^2}\xi(y).
\tag{112.4}
$$
因此一维常标量曲率的方程只要求 $\xi$ 是关于矩坐标的二次多项式（含可能退化为一次或常数的情况）。不过解的常数仍取决于几何边界行为：在一个开区间里任取正二次函数，未必能延拓到给定的紧曲面。下一章将在射影直线中精确计算这种边界条件。

## 习题

<div data-mb-exercise="ch112-ex01">

**练习 112.1。** 取 $\phi(x)=\frac12\sum_{j=1}^n a_jx_j^2$，其中 $a_j>0$。用 (112.3) 求对应的标量曲率，并用 (112.1) 核对。

</div>

<div data-mb-exercise="ch112-ex02">

**练习 112.2。** 设 $B=B_1\times B_2$，$\phi(x,x')=\phi_1(x)+\phi_2(x')$ 且各 Hessian 正定。用 Abreu 公式证明积度量的标量曲率为两因子标量曲率之和。

</div>

<div data-mb-exercise="ch112-ex03">

**练习 112.3。** 对 $\mathbb P^n$ 射影单纯形上的 $H=\operatorname{diag}(y_j)-yy^T$，直接求 $\sum_i\partial_{y_i}H_{ij}$，再对 $y_j$ 求和微分，核对常标量曲率的数值。

</div>

<div data-mb-exercise="ch112-ex04">

**练习 112.4。** 在复一维，令 $\phi(x)=e^x$。求矩坐标 $y$、$\xi(y)$ 及标量曲率，并将所得与原复坐标 $z=e^{x/2+i\theta}$ 的度量形式核对。

</div>

<div data-mb-exercise="ch112-ex05">

**练习 112.5。** 在一维矩区间 $Y$ 上，给定光滑正函数 $\xi(y)>0$。若它对应某个严格正势，则由 $dy/dx=\xi(y)$ 如何恢复 $x$ 及 $\phi$？证明在曲率为常数 $s$ 时 $\xi(y)$ 必须有形式 $-sy^2/2+Ay+B$。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十二章)
