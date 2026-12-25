# 第七十七章　单位球和多圆盘的内蕴距离与无穷小范数

单位球和多圆盘都被韦氏坐标装在同一个外接立方里，但它们的内蕴几何并不一样。在球心，一个切向量的代价是欧氏范数；在多圆盘中心，最先撞边界的那个坐标说了算。要把这个直观变成公式，先用自同构把一个点移到中心，再从同一个方向同时造出一枚测试函数和一条圆盘，夹住上一章给出的两种距离。

## 77.1　单位球里的移心变换

设 $\mathbb B^n=\{z\in\mathbb C^n:\|z\|_2<1\}$，$\langle z,a\rangle=\sum_j z_j\bar a_j$。对 $a\ne0$ 在 $\mathbb B^n$ 中，令 $P_a$ 为到 $\mathbb C a$ 的正交投影，$Q_a=I-P_a$，$s_a=(1-\|a\|_2^2)^{1/2}$。定义
$$
             \Phi_a(z)=
             \frac{a-P_a z-s_a Q_a z}{1-\langle z,a\rangle},
                          \qquad  \Phi_0(z)=-z .
\tag{77.1}
$$
分母不为零，因为 $|\langle z,a\rangle|\le\|z\|\,\|a\|<1$。酉变换不改单位球及其范数，所以检验 (77.1) 可设 $a=(r,0,\ldots,0)$，$0<r<1$。此时 $z=(z_1,z')$，
$$
             \Phi_a(z)=\left(\frac{r-z_1}{1-rz_1},
                       \frac{-\sqrt{1-r^2}\,z'}{1-rz_1}\right).
$$
第一分量的圆盘恒等式给
$$
               1-\|\Phi_a(z)\|_2^2
                  =\frac{(1-r^2)(1-\|z\|_2^2)}{|1-rz_1|^2}>0 .
\tag{77.2}
$$
第一分量做两次变换还原 $z_1$，而第二次的分母 $1-r(\Phi_a(z))_1=(1-r^2)/(1-rz_1)$，故其余分量也还原。由此 $\Phi_a$ 是自身为逆的全纯自同构，且交换 $0,a$。$a=0$ 时也直接成立。

## 77.2　径向圆盘和测试函数给同一个值

对球内两点 $a,b$，先由 (77.1) 将第一点送到零。对 $u\in\mathbb B^n\setminus\{0\}$，取测试函数 $F(z)=\langle z,u/\|u\|_2\rangle$ 与圆盘 $h(\zeta)=\zeta u/\|u\|_2$。它们给
$$
       c_{\mathbb B^n}(0,u)\ge \rho_\Delta(0,\|u\|_2)
             \ge k_{\mathbb B^n}(0,u),
$$
因为 $F(u)=\|u\|_2$，且 $h(0)=0,h(\|u\|_2)=u$；与[第七十六章](76_caratheodory_and_kobayashi_distances.md)的 $c\le k$ 合起来恰有等号，$u=0$ 也可单独读为零。用双全纯不变性即得
$$
       c_{\mathbb B^n}(a,b)=k_{\mathbb B^n}(a,b)
                      =\operatorname{arctanh}\|\Phi_a(b)\|_2 .
\tag{77.3}
$$

在多圆盘 $\Delta^n$ 中，逐坐标圆盘自同构将 $a$ 移到零。对中心与 $u\ne0$，令 $r=\max_j|u_j|$。一个取到最大模长的坐标函数给 $c(0,u)\ge\operatorname{arctanh}r$，而圆盘 $\zeta\mapsto \zeta u/r$ 给相反的 $k$ 上界。因此
$$
             c_{\Delta^n}(a,b)=k_{\Delta^n}(a,b)
                              =\max_j\rho_\Delta(a_j,b_j).
\tag{77.4}
$$
这说明用圆盘链定义的距离未必真的需要多段：在这两个域上已经找到实现距离的一段。

两种模型的这个距离都完备。若一列点对 $k$ 是 Cauchy 列，其到原点的 $k$ 距离有界，(77.3)–(77.4) 使它有限制地留在一个半径严格小于一的闭球或闭多圆盘内。又因 $\rho_\Delta(a,b)\ge|\phi_a(b)|\ge |a-b|/2$，球内可取对准两点差向量的单位线性函数、多圆盘内可取差值最大的坐标，得到 $k(a,b)\ge\tfrac12\|a-b\|$（各取欧氏范数或最大范数）。因此序列在 Euclidean 意义下收敛到域内一点；由显式公式的连续性，也在 $k$ 意义下收敛。

## 77.3　无穷小范数从另一组极值定义得到

对复流形 $X$、$x\in X$ 和全纯切向量 $v$，定义 Carathéodory 的无穷小量与 Kobayashi–Royden 的无穷小量：
$$
 \begin{aligned}
      \gamma_X(x;v)&=\sup_{F:X\to\Delta\ {\rm hol}}
                              \frac{|dF_x(v)|}{1-|F(x)|^2},\\
      \kappa_X(x;v)&=\inf\{1/r:\ r>0,\ h:\Delta\to X\ {\rm hol},\
                                   h(0)=x,\ dh_0(1)=r v\}.
 \end{aligned}
\tag{77.5}
$$
$v=0$ 时两者均为零（第二式可以取常值圆盘与任意 $r$）。$v\ne0$ 时，小坐标图的直线圆盘保证第二式有候选。对任一候选 $F,h,r$，用 (76.2) 在 $F\circ h$ 的零点参数处估计导数，得
$r\,|dF_x(v)|/(1-|F(x)|^2)\le1$，所以 $\gamma_X\le\kappa_X$；两者都因全纯复合而不增加，在双全纯同构下不变。这里直接用无穷小定义，不预设一般流形上 (76.4) 与某个积分长度的关系。

在球的中心，沿 $v$ 的线性函数与沿 $v$ 的径向圆盘分别给 $\gamma\ge\|v\|_2$、$\kappa\le\|v\|_2$。故两者均为 $\|v\|_2$。对 $a\ne0$，将 $v=v_\parallel+v_\perp$ 按 $\mathbb C a$ 正交分解。将 $a$ 酉移到 $(r,0,\ldots,0)$，对 (77.1) 在 $a$ 求导：沿第一坐标的缩放绝对值为 $1/(1-r^2)$，对其他坐标为 $1/\sqrt{1-r^2}$。从而
$$
          \gamma_{\mathbb B^n}(a;v)^2=\kappa_{\mathbb B^n}(a;v)^2
              =\frac{\|v_\parallel\|^2}{(1-\|a\|^2)^2}
                    +\frac{\|v_\perp\|^2}{1-\|a\|^2}.
\tag{77.6}
$$
多圆盘中心同样用坐标函数和径向圆盘给最大范数 $\max_j|v_j|$。逐坐标移到中心时导数的绝对值为 $(1-|a_j|^2)^{-1}$，所以两者均为
$\max_j |v_j|/(1-|a_j|^2)$。这说明两个中心的不同不只是记号：一个切向量的各分量以平方相加，另一个只记最大分量。

## 习题

<div data-mb-exercise="ch77-ex01">

**练习 77.1。** 对 $a=(1/2,0)$、$b=(0,1/3)$，分别求两点在 $\mathbb B^2$ 和 $\Delta^2$ 中的 $k$ 距离，并比较大小。

</div>

<div data-mb-exercise="ch77-ex02">

**练习 77.2。** 在 $\mathbb B^2$ 取 $a=(3/5,0)$。分别计算切向量 $v=(1,0),(0,1),(1,1)$ 的 $\kappa_{\mathbb B^2}(a;v)$，明确指出平行和垂直方向的代价差异。

</div>

<div data-mb-exercise="ch77-ex03">

**练习 77.3。** 给定球内两个不同点 $a,b$，显式构造一枚圆盘 $h:\Delta\to\mathbb B^n$ 与其全纯左逆 $F:\mathbb B^n\to\Delta$，使 $a,b$ 都在圆盘像中。证明 $h$ 在圆盘上对 $c,k$ 都保持距离。

</div>

<div data-mb-exercise="ch77-ex04">

**练习 77.4。** 证明 $n\ge2$ 时 $\mathbb B^n$ 与 $\Delta^n$ 不可能双全纯。提示：若有，先用多圆盘自同构把球心的像送到零，再比较导数给出的线性等距和范数的平行四边形恒等式。

</div>

<div data-mb-exercise="ch77-ex05">

**练习 77.5。** 在单位球或多圆盘中，若一列点趋向 Euclidean 边界，证明其到任意固定域内点的 $k$ 距离趋于无穷。再证明任意有限半径的闭 $k$ 球在 Euclidean 拓扑下紧。

</div>

[本章习题解答](SOLUTIONS.md#第七十七章)
