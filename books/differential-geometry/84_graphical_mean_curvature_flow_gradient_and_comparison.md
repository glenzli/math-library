# 第八十四章　图像平均曲率流的倾角是否会继续变陡

图像平均曲率流的方程具有依赖于梯度的主系数。若梯度增大，则沿梯度方向的扩散系数减小，故函数值估计不能单独控制方程的抛物性。本章从单位法向的演化及固定水平坐标中的微分方程分别导出梯度估计，并证明周期图像的比较原理。梯度控制是延拓理论的先验估计之一，与完整的全局光滑性结论有别。

## 84.1 法向本身也满足空间热演化

仍用第八十二章的 Euclidean 超曲面记号：$\partial_tF=Hn$，$A=g^{-1}h$，$H=\operatorname{tr}A$，$S=|h|^2$。在固定时刻及固定一点取空间正交标架 $\nabla_{e_i}e_j=0$，由 Weingarten 公式 $D_{e_i}n=-dF(Ae_i)$，
$$
 \begin{aligned}
 \Delta n&=-\sum_i D_{e_i}(dF(Ae_i))\\
         &=-dF\left(\sum_i(\nabla_{e_i}A)e_i\right)
                           -\sum_i h(e_i,Ae_i)n\\
         &=-dF(\nabla H)-Sn .
 \end{aligned}
$$
最后一步用了 Codazzi 的缩并和 $h(e_i,Ae_i)=|Ae_i|^2$。另一方面，由第八十二章的法向时间导数 $n_t=-dF(\nabla H)$（见第 82.1 节），得
$$
 (\partial_t-\Delta)n=Sn.
 \tag{84.1}
$$
对任意环境固定单位向量 $e$，令 $w=\langle n,e\rangle$，取内积即得 $(\partial_t-\Delta)w=Sw$。若 $w>0$，它的倒数 $v=w^{-1}$ 满足
$$
 \boxed{(\partial_t-\Delta)v=-Sv-\frac2v|\nabla v|^2.}
 \tag{84.2}
$$
证明只需要一般的链式法则：
$(\partial_t-\Delta)f(w)=f'(w)(\partial_t-\Delta)w-f''(w)|\nabla w|^2$，代入 $f(w)=1/w$ 即得。也可将 $e$ 取为平坦环境中的平行单位向量场，局部推导不变。若紧致无边界参数域上的倾角始终为正，且采用纯法向参数化，则 (84.2) 给出 $v$ 的最大值不增；但在 Euclidean 环境中不存在所有点均具有统一正倾角的非空紧闭浸入。以下改在平坦积环境中讨论周期图像。

这里余维一且环境平坦；在平坦积环境中，以平行标架对环境向量各分量计算也得到相同公式。对已有紧致无边界流，若 $w(0)>0$，则从 $(\partial_t-\Delta)w=Sw$ 的最大原理知其最小值保持正下界，故倒数演化的使用有正性保障。

Euclidean 紧闭图像的障碍可直接证明：若 $\langle n,e\rangle>0$，则向 $e^\perp$ 的正交投影在每一点的切空间上可逆，故由逆函数定理是局部微分同胚。非空紧参数域的投影像既紧致又在 $\mathbb R^m$ 中为开集，对 $m\ge1$ 不可能。平坦环面是紧致的，周期图像不存在此障碍。

## 84.2 固定水平坐标时，漂移项恰好抵消

令 $\mathbb T^m=\mathbb R^m/\Lambda$ 为由全秩格子 $\Lambda$ 给出的平坦环面。设 $f(x,t)$ 是其上给定的光滑周期实函数，图像 $F_t(x)=(x,f(x,t))$ 浸入平坦积环境 $\mathbb T^m\times\mathbb R$。由 (80.5)，
$$
 f_t=\sum_{i,j}a^{ij}(Df)f_{ij},\qquad
 a^{ij}(p)=\delta_{ij}-\frac{p_i p_j}{1+|p|^2}.
 \tag{84.3}
$$
这个参数化的速度不是纯法向。写 $W=\sqrt{1+|Df|^2}$，向上法向 $n=(-Df,1)/W$，$g^{ij}=a^{ij}(Df)$。从 $(0,f_t)=Hn+dF(b)$ 的切向投影求得
$$
 g_{ij}b^j=f_t f_i,\qquad b^k=\frac{f_t f_k}{1+|Df|^2} .
$$
因此 (84.1) 在图像参数化下须在时间导数中加入 $D_b n$；对于倾角函数 $w$ 及其倒数 $v$，将原算子 $\partial_t-\Delta_g$ 替换为 $\partial_t-\Delta_g-b^k\partial_k$。该漂移项源自参数化的切向速度，不改变几何法向运动。

重参数化公式亦可逐项说明：若先在纯法向参数下取法向 $n$，再用随时间的定义域微分同胚过渡到图像参数，链式法则产生沿切向速度 $dF(b)$ 的导数 $D_b n$。对标量内积及其倒数，该项正是 $b^k\partial_k$。

直接由图像的 Gauss 分解取切向系数，
$$
 \Gamma^k_{ij}=g^{k\ell}\langle (0,f_{ij}), F_\ell\rangle
              =\frac{f_k f_{ij}}{1+|Df|^2}.
$$
故 $(g^{ij}\Gamma^k_{ij})=b^k$，其中用到了 (84.3)。对任意标量 $v$，$\Delta_g v =g^{ij}\partial_{ij}v-b^k\partial_k v$。取 $e$ 为竖直平行单位向量时，$w=1/W$、$v=W$，几何演化式 (84.2) 于是变成
$$
 \boxed{\left(\partial_t-a^{ij}(Df)\partial_{ij}\right)W
       =-SW-\frac2W g^{ij}(\partial_i W)(\partial_j W)\le0.}
 \tag{84.4}
$$
式中最后的平方范数由图像的诱导度量计算，而非水平 Euclidean 度量。

在任意紧的已有光滑时间段内，利用 $W-\epsilon t$ 的最大点反证即可得 $\max W(t)\le\max W(0)$。在该点 $D(W-\epsilon t)=0$，其空间 Hessian 半负定，与正定矩阵 $a$ 缩并非正，时间左导数非负，和方程左端严格小于零矛盾。故初始斜率上界 $M_0=\max|Df(0)|$ 给出
$$
 \max |Df(t)|\le M_0,\qquad
 \frac{1}{1+M_0^2}I\ \le a(Df(t))\le I .
 \tag{84.5}
$$
在给定的紧光滑时间段内，梯度有限且主系数正定，故上述反证不依赖事先给定时间一致的抛物常数。所得梯度上界不依赖该时间段长度，可防止主部因梯度增大而退化；高阶估计及光滑延拓仍须另行论证。

任意两个已有光滑时刻之间可重新应用最大原理，故梯度上确界单调不增，而不只是全时段由初值控制。若初始梯度处处为零，在连通平坦环面上初值为常数；由上界仍处处有零梯度，再代回方程知高度也不随时间变化。

## 84.3 从固定坐标独立检查梯度最大原理

取空间偏导 $w_k=\partial_k f$，直接微分 (84.3)，
$$
 (w_k)_t=a^{ij}\partial_{ij}w_k+B^\ell\partial_\ell w_k,\qquad
 B^\ell=\sum_{i,j}\frac{\partial a^{ij}}{\partial p_\ell}(Df)f_{ij}.
 \tag{84.6}
$$
每个偏导分量共用同一套主系数和漂移。记 $q=\sum_k w_k^2$，乘积法则给
$$
 (\partial_t-a^{ij}\partial_{ij}-B^\ell\partial_\ell)q
        =-2\sum_{i,j,k} a^{ij}(\partial_i w_k)(\partial_j w_k)\le0.
 \tag{84.7}
$$
在空间最大点，漂移项为零且右端非正，故最大值单调不增。这一证明不依赖单位法向演化式，可独立导出 (84.5) 的梯度界。类似地，对任意固定水平向量 $\xi$，函数 $\xi\cdot Df$ 满足 (84.6) 中同一线性方程，其最大值不增、最小值不减。

## 84.4 两张图像之间的比较

设 $f,\tilde f$ 是同一平坦环面上的两个给定光滑解，写 $z=f-\tilde f$。相减给
$$
 z_t=a^{ij}(Df) z_{ij}+
         (a^{ij}(Df)-a^{ij}(D\tilde f))\tilde f_{ij}.
$$
对系数作线段积分展开，即
$$
 a^{ij}(Df)-a^{ij}(D\tilde f)
    =\sum_\ell\left(\int_0^1 \partial_{p_\ell}a^{ij}
                      (D\tilde f+\theta Dz)\,d\theta\right) z_\ell .
$$
于是 $z$ 又满足一个没有零阶项的线性抛物方程（系数由已知的两个解决定）。最大值与最小值原理给
$$
 \min_x z(x,0)\le z(x,t)\le\max_x z(x,0).
 \tag{84.8}
$$
若两解初值相同，则其差初始为零，由 (84.8) 可知在公共光滑区间内两解相同。此为给定光滑解的唯一性，并非光滑解的存在性证明。对于具有侧边界的坐标域，还须在比较式中加入相应的边界数据；周期性在此消除了侧边界项。

对任意公共光滑时间 $t_0$，(84.8) 在以 $t_0$ 为初始时刻的区间仍成立。取上下界的绝对值最大值得
$$
 \|f(t)-\tilde f(t)\|_{L^\infty(\mathbb T^m)}
 \le\|f(t_0)-\tilde f(t_0)\|_{L^\infty(\mathbb T^m)},\qquad t\ge t_0.
$$
这是同一固定水平参数域上解的稳定性估计，并不等同于其两张环境子流形的逐点距离估计。

## 习题

<div data-mb-exercise="ch84-ex01">

**练习 84.1。** 直接将 (84.2) 乘以 $2v$ 并使用平方的乘积规则，计算 $(\partial_t-\Delta)v^2$。说明其平方耗散系数，并在静态仿射平面上核对。

</div>

<div data-mb-exercise="ch84-ex02">

**练习 84.2。** 在图像坐标中计算偏导 $w_k$ 的漂移向量 $B^\ell$。若 $Df=0$ 的一点，求此时 $B$、主系数 $a$ 以及方程 (84.7) 的右端。

</div>

<div data-mb-exercise="ch84-ex03">

**练习 84.3。** 设两个周期图像在初始时刻满足 $f-\tilde f\ge c>0$。证明所有共同光滑时刻仍有同样的竖直间隔；再证明任一单独解的高度振幅 $\max f-\min f$ 不增加。为什么这些并不控制不同参数点之间的环境距离？

</div>

<div data-mb-exercise="ch84-ex04">

**练习 84.4。** 对水平周期为 $\ell$ 的一维图像，令 $w=f_x$。证明平均高度 $\ell^{-1}\int f\,dx$ 守恒，并精确计算 $\frac d{dt}\int w^2dx$。若初始 $|w|\le M_0$，用 $w$ 的零平均性及 Cauchy–Schwarz 证明
$$
 \int w(x,t)^2dx\le e^{-2t/((1+M_0^2)\ell^2)}\int w(x,0)^2dx .
$$
不需要求锐指数。

</div>

<div data-mb-exercise="ch84-ex05">

**练习 84.5。** 给定光滑周期初值 $f_0$，设解存在。固定水平平移 $h$，证明 $|f(x+h,t)-f(x,t)|$ 的空间最大值不增，并利用它给出另一条梯度界的证明。

</div>

[查看本章题解](SOLUTIONS.md#第八十四章)
