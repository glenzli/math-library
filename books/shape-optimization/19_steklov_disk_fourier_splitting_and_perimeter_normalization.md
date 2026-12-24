# 第十九章　圆盘的重频率只看边界的哪一个 Fourier 模

半径固定的圆盘上，一对正弦、余弦振型总是共享一个 Steklov 频率。沿边界随手刻一圈起伏，是否每一个波形都会把这对频率拆开？上一章的小矩阵给出一个意外简单的读法：平均半径只让两条频率一起移，唯独某一个角向 Fourier 模能在一阶把它们分开。把周长精确拉回原来的值后，连共同的移动也可以清楚地消去。

## 19.1　两条乘积恒等式就是频率选择规则

取圆盘 $D_R$，半径 $R>0$，其第 $m\ge1$ 个正频率簇为 $\sigma_{2m-1}=\sigma_{2m}=m/R$（以 $\sigma_0=0$ 起数）。按[第十二章](12_steklov_spectrum_and_annular_modes.md)的圆盘谱，可取 $b_0$ 正交归一基
$$
u_c(r,\theta)=\frac{(r/R)^m\cos(m\theta)}{\sqrt{\pi R}},\qquad
u_s(r,\theta)=\frac{(r/R)^m\sin(m\theta)}{\sqrt{\pi R}}.
$$
边界位移的法向速度为 $h(\theta)$，其平均及非零频率的系数用
$$
\bar h=\frac1{2\pi}\int_0^{2\pi}h,\qquad
a_k=\frac1\pi\int_0^{2\pi}h(\theta)\cos(k\theta)\,d\theta,\qquad
b_k=\frac1\pi\int_0^{2\pi}h(\theta)\sin(k\theta)\,d\theta
$$
表示，第一积分也对 $d\theta$。这里的 $h$ 有长度单位；若把它写成 $R$ 乘相对起伏，计算中的量纲将随之简化。

**定理 19.1（圆盘 Steklov 双簇）。** 在上述顺序的基中，[上一章](18_hadamard_steklov_boundary_mass_and_clusters.md)的 Hadamard 矩阵为
$$
M_m(h)= -\frac{m}{R^2}\bar h I_2
 -\frac{m(2m+1)}{2R^2}
 \begin{pmatrix}a_{2m}&b_{2m}\\b_{2m}&-a_{2m}\end{pmatrix}. \tag{19.1}
$$
记 $\rho_m=\sqrt{a_{2m}^2+b_{2m}^2}$、$K_m=m(2m+1)/(2R^2)$。有序双簇的展开分别是
$$
\begin{aligned}
\sigma_{2m-1}(t)&=\frac mR-\frac m{R^2}\bar h\,t-K_m\rho_m |t|+O(t^2),\\
\sigma_{2m}(t)&=\frac mR-\frac m{R^2}\bar h\,t+K_m\rho_m |t|+O(t^2).
\end{aligned} \tag{19.2}
$$

**证明。** 在圆周上 $\partial_\tau=R^{-1}\partial_\theta$、$H=1/R$、$ds=R\,d\theta$。把基函数代入 (18.3)，去掉共同因子 $1/(\pi R)$ 后，余弦基对角项的密度为
$$
\frac{m^2}{R^2}\sin^2(m\theta)-\frac{m(m+1)}{R^2}\cos^2(m\theta)
=-\frac{m}{2R^2}-\frac{m(2m+1)}{2R^2}\cos(2m\theta).
$$
正弦基对角项换成相反的余弦符号。交叉项的切向梯度乘积为负，合并边界质量项后为 $-m(2m+1)\sin(2m\theta)/(2R^2)$，去掉的共同因子相同。乘 $h\,ds$ 积分，就读出 (19.1) 的三个 Fourier 系数。无迹小矩阵的特征值为 $\pm\rho_m$，而对 $t>0$ 和 $t<0$，排在前面的支路互换，所以有序结果写成 $|t|$。没有 $2m$ 模时只能断言这一对一阶不分裂，不能据此判断二阶或以后。

**例 19.2（一个边界模只选中一对频率）。** 取 $R=1$ 且 $h(\theta)=\cos 4\theta$。对于 $m=2$，有 $a_4=1$、其余所需系数为零，双簇为 $2-5|t|+O(t^2)$ 和 $2+5|t|+O(t^2)$。所有 $m\ne2$ 的双簇一阶都不动。若把余弦改为 $\sin 4\theta$，两条斜率不变，但产生分裂的是余弦基与正弦基的斜向组合，不再各用原基。进一步的圆盘一阶、二阶结果可对读[近圆域在面积归一化下的研究](https://arxiv.org/abs/2504.21768)。

## 19.2　精确保周长，并非只写一句一阶约束

设 $P(t)$ 为实际变形后域的周长，$P_0=2\pi R$。用缩放 $s_t=P_0/P(t)$ 定义 $\widetilde\Omega_t=s_t\Omega_t$，它对每个小 $t$ 都有同一周长。周长变分满足 $P'(0)=\int_{\partial D_R}H h\,ds=2\pi\bar h$。由于 Steklov 谱在长度缩放时乘逆比例，
$$
\sigma_j(\widetilde\Omega_t)=\frac{P(t)}{P_0}\sigma_j(\Omega_t).
$$
一阶新乘子为 $1+t\bar h/R$，给基准频率 $m/R$ 加了 $t m\bar h/R^2$，正好抵消 (19.2) 的共同漂移。保周长后的双簇变为
$$
\frac mR-K_m\rho_m|t|+O(t^2),\qquad \frac mR+K_m\rho_m|t|+O(t^2). \tag{19.3}
$$
若改作面积精确归一，圆盘上面积的导数 $\int_{\partial D_R}h\,ds=2\pi R\bar h$ 与面积对尺度的二次齐次性，会给完全相同的一阶抵消；二阶却不应因此认为也相同。

因此在固定周长下，圆盘每一完整双簇的和一阶驻定，但只要有 $2m$ 模，簇里较小者降低、较大者上升。对 $m=1$ 的较小者，这与第十三章的 Weinstock 最大性方向相容，但不是它的全局证明。从 (19.3) 也不能断言某个较小的高阶成员在任意邻域都是极大，因为一阶不分裂的扰动还要看更高阶项。

## 习题

<div data-mb-exercise="ch19-ex01">

**习题 19.1。** 取 $h(\theta)=R(a_0+a\cos4\theta+b\sin4\theta)$，求 $m=2$ 双簇的 Hadamard 矩阵及两有序展开；再说明 $m=1$ 双簇的一阶变化。

</div>

<div data-mb-exercise="ch19-ex02">

**习题 19.2。** 取单位圆盘与 $h=b\sin4\theta$，其中 $b>0$。给出 $m=2$ 原空间内产生两根斜率的归一线性组合，指出 $t>0$ 时哪个组合给较小的支路。

</div>

<div data-mb-exercise="ch19-ex03">

**习题 19.3。** 取 $h(\theta)=a\cos\theta+b\sin\theta$，检查所有双簇的一阶导数。再求圆心平移 $t(a,b)$ 的圆的径向图至二阶，解释仅取径向图 $R+t h$ 为什么并不是真正的平移。

</div>

<div data-mb-exercise="ch19-ex04">

**习题 19.4。** 对任意光滑法向速度 $h$，求 $\left. \frac d{dt}\right|_{0} \bigl[P(t)(\sigma_{2m-1}(t)+\sigma_{2m}(t))\bigr]$ 与 $\left. \frac d{dt}\right|_{0} \bigl[P(t)^2\sigma_{2m-1}(t)\sigma_{2m}(t)\bigr]$。为什么不必要求排序的每一项本身可微？

</div>

<div data-mb-exercise="ch19-ex05">

**习题 19.5。** 给定 $\bar h=0$ 且 $\pi^{-1}\int_0^{2\pi}h(\theta)^2\,d\theta\le1$。对固定 $m$，最大化两条有序 Steklov 支路的右侧斜率之差，并刻画取等的速度。只考虑一阶，不要求这种速度是有限幅度的全局最优形状。

</div>

[本章习题解答](SOLUTIONS.md#第十九章)
