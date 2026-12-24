# 第二十一章　没有锐棱的凸体，为什么也有同一个外偏移多项式

上一章的棱系数需要沿所有棱累加外折角，一颗球却没有任何一条棱可以拿来做这件事。正确的变化不是把棱系数设为零，而是让越来越多的小折角一起取极限。只要能证明几个固定半径下的偏移体积都收敛，整个多项式的系数便由这些读数唯一确定。二次项还有另一种完全不提棱的读法：对所有方向的支撑距离积分。

## 21.1 把 Hausdorff 误差变成半径的误差

令 $K$ 为 $\mathbb R^3$ 中非空紧凸集，允许它没有内部。记 $K_t=K+B_t$，体积均指三维 Lebesgue 体积。两个紧集 $K,L$ 的 Hausdorff 距离不超过 $\varepsilon$，就是 $K\subset L_\varepsilon$、$L\subset K_\varepsilon$。由于 $B_a+B_b=B_{a+b}$，当 $t\ge\varepsilon$ 时有
$$
K_{t-\varepsilon}\subset L_t\subset K_{t+\varepsilon}.
\tag{21.1}
$$
第一包含由 $K\subset L_\varepsilon$ 后加 $B_{t-\varepsilon}$ 得到；第二包含同理。我们只需把一个几何形状的差别换成同一个形状的两个半径差别。

固定 $K$，当 $s\downarrow t$ 时，$K_s$ 从外递减到 $K_t$；由紧性有界与体积测度连续性，体积也从上趋到 $\operatorname{vol}(K_t)$。对 $t>0$ 可从下控制：取 $x_0\in K$，令 $\lambda=(t-\varepsilon)/t$，$0\le\varepsilon<t$。凸性保证
$$
x_0+\lambda(K_t-x_0)\ \subset\ K_{t-\varepsilon}.
$$
因为对 $x=k+z$（$k\in K,|z|\le t$），缩放后的 $K$ 部分是 $x_0+\lambda(k-x_0)\in K$，余下 $\lambda z$ 长度至多 $t-\varepsilon$。所以缩小半径后体积至少为 $\lambda^3\operatorname{vol}(K_t)$，至多为 $\operatorname{vol}(K_t)$。结合（21.1），若一列紧凸集在 Hausdorff 距离下趋于 $K$，对每个固定 $t>0$，它们的偏移体积趋于 $\operatorname{vol}(K_t)$。这里不要求 $K$ 自身有正体积。

## 21.2 三个半径确定三项系数

**定理 21.1（凸体的三维外偏移多项式）。** 对任意非空紧凸集 $K\subset\mathbb R^3$，存在唯一非负系数 $a_0,a_1,a_2$，使
$$
\operatorname{vol}(K_t)=a_0+a_1t+a_2t^2+\frac{4\pi}{3}t^3\qquad(t\ge0).
\tag{21.2}
$$
$a_0=\operatorname{vol}(K)$。在紧凸集之间，这三个系数对 Hausdorff 收敛连续。

**证明。** 对 $\varepsilon>0$，由紧性在 $K$ 选有限 $\varepsilon$ 网，取它的凸包并加入 $x_0+\varepsilon e_i$ 与 $x_0-\varepsilon e_i$（$1\le i\le3$）这六点后再取凸包。得有内点的凸多面体 $P_\varepsilon$。它每一点都在 $K_\varepsilon$ 内，因为后者凸且含上述全部顶点；而 $K$ 的每点距网至多 $\varepsilon$，所以 $K\subset (P_\varepsilon)_\varepsilon$。因此 Hausdorff 距离趋零。

由[上一章](20_polyhedral_parallel_volume_and_normal_cones.md)的多面体公式，减去共同的三次项后，只剩二次多项式。任取三个正且互异的半径 $t_1,t_2,t_3$，得到三元线性系统，矩阵的各行为 $(1,t_i,t_i^2)$。该矩阵可逆，因为一个二次多项式若在三个互异位置为零，就恒为零。由 §21.1，三个体积读数分别收敛；乘固定逆矩阵得多面体的三个系数分别收敛到非负数 $a_0,a_1,a_2$。再对任一正 $t$ 取极限，得到（21.2）；令 $t\downarrow0$ 由从上连续性得 $a_0$ 是原体积并补上 $t=0$。唯一性已由三个读数给出。对任意一列紧凸集重复这三点读数的线性反解，便证明三个系数对 Hausdorff 收敛连续。

多面体情形中，$a_1$ 是面面积之和，$a_2$ 是棱长与外折角乘积的一半；对一般紧凸集，上述证明已经给出它们由体积读数定义的无歧义延拓。这里不需要预先将一般凸集的边界分成光滑片，也不把结论推广到越过法向交会位置的任意非凸形状。

## 21.3 从大半径也能读出二次项

对 $u\in S^2$，支撑函数是 $h_K(u)=\max_{x\in K}\langle u,x\rangle$，即沿 $u$ 方向的最远投影。若不把原点放在 $K$ 中，$h_K$ 可以在某些方向为负，但其球面积分不会受原点平移影响。

**定理 21.2（支撑函数给二次项）。** 用单位球面的面积元 $d\omega$，有
$$
a_2(K)=\int_{S^2}h_K(u)\,d\omega(u).
\tag{21.3}
$$
特别地，若 $K\subset L$，则 $a_2(K)\le a_2(L)$；且对任意非空紧凸集，
$$
|a_2(K)-a_2(L)|\le4\pi\, d_{\rm H}(K,L).
\tag{21.4}
$$

**证明。** 设 $K\subset B_R$，$t>2R$。此时每个以 $x\in K$ 为心、半径 $t$ 的球都包含原点；沿单位方向 $u$，它的出界半径由 $|ru-x|=t$ 解得
$$
r_t(u,x)=\langle u,x\rangle+
\sqrt{t^2-|x-\langle u,x\rangle u|^2}.
$$
$K_t$ 是这些球的并，沿 $u$ 的半径是关于 $x$ 的最大值。由于 $|x-\langle u,x\rangle u|\le R$，有
$$
0\le t-\sqrt{t^2-|x-\langle u,x\rangle u|^2}\le R^2/t .
$$
在整个球面上一致得到 $r_t(u)=t+h_K(u)+O(R^2/t)$。用球坐标积分，
$$
\operatorname{vol}(K_t)=\tfrac13\int_{S^2} r_t(u)^3\,d\omega
=\tfrac{4\pi}{3}t^3+t^2\int_{S^2}h_K\,d\omega+O(t R^2).
$$
将立方项减去再除以 $t^2$，取 $t\to\infty$，由（21.2）只剩 $a_2$，即得（21.3）。若 $K\subset L$，各方向支撑值不减。若 Hausdorff 距离为 $\varepsilon$，从 $K\subset L+B_\varepsilon$ 知每个方向 $h_K\le h_L+\varepsilon$，反向同理。积分给（21.4）。若平移一个向量 $v$，支撑值加 $\langle u,v\rangle$；成对积分 $u,-u$ 可见其总和为零。

**例 21.3（没有厚度的圆盘仍有二次项）。** 将半径 $R$ 的闭圆盘置于 $z=0$ 平面。膨胀后在高度 $z\in[-t,t]$ 的水平截面是半径 $R+\sqrt{t^2-z^2}$ 的圆盘。因此
$$
\operatorname{vol}(K_t)=\int_{-t}^t\pi(R+\sqrt{t^2-z^2})^2\,dz
=2\pi R^2t+\pi^2 Rt^2+\frac{4\pi}{3}t^3.
$$
也可以用（21.3）核对：方向与垂直轴夹角为 $\theta$ 时，$h_K=R\sin\theta$；球面积元为 $\sin\theta\,d\theta\,d\lambda$，故积分是 $2\pi R\int_0^\pi\sin^2\theta\,d\theta=\pi^2R$。零三维体积并不意味着外偏移新增体积只有三次项。

## 习题

<div data-mb-exercise="ch21-ex01">

**习题 21.1。** 对长度为 $\ell>0$ 的空间线段，直接分解 $K_t$ 求外偏移多项式。用（21.3）再算一遍二次项。

</div>

<div data-mb-exercise="ch21-ex02">

**习题 21.2。** 设 $K$ 是半径 $R\ge0$、球心 $v$ 任意的闭球（$R=0$ 为一点）。从两球相加求三个系数，并用支撑积分独立复核 $a_2$。

</div>

<div data-mb-exercise="ch21-ex03">

**习题 21.3。** 对任意非空紧凸 $K$ 及 $\varepsilon\ge0$，求 $a_2(K_\varepsilon)-a_2(K)$。分别用（21.3）和将 $t$ 替换为 $t+\varepsilon$ 的办法给出推导。

</div>

<div data-mb-exercise="ch21-ex04">

**习题 21.4。** 假定只测得半径 $1,2,3$ 的三个偏移体积 $V_1,V_2,V_3$。写出从这些数精确求 $a_0,a_1,a_2$ 的公式。特别指出为何不应直接对 $V_j$ 用二次差分而忽略三次项。

</div>

<div data-mb-exercise="ch21-ex05">

**习题 21.5。** 证明（21.4）的常数 $4\pi$ 对所有紧凸集不能减小。构造任意给定误差 $\varepsilon>0$ 时达到等号的一对紧凸集。

</div>

[查看本章题解](SOLUTIONS.md#第二十一章)
