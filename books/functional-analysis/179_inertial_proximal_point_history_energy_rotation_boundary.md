# 第一百七十九章 惯性近端点迭代的历史能量与旋转稳定性边界

相较于普通近端点算法，惯性近端点算法先利用最近的位移作外推，再应用极大单调算子的预解。对于一般单调算子，特别是具有反对称部分的算子，惯性参数的选择影响稳定性。本章建立控制位置及相邻位移的正定二次型，证明惯性近端点算法的弱收敛性及强单调情形下的几何收敛率，最后研究二维旋转算子所给出的稳定性边界。

## 179.1 惯性外推与近端包含式

设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 极大单调且零点集 $Z\ne\varnothing$。给定 $x_{-1},x_0\in H$、固定步长 $\tau>0$ 与惯性系数 $0<\alpha<1/3$，记

$$
d_k=x_k-x_{k-1},\qquad y_k=x_k+\alpha d_k,\qquad
x_{k+1}=J_{\tau A}y_k.
$$

第139章的 Minty 定理保证预解在全空间有定义且为单值映射；相应图关系为

$$
w_{k+1}=\frac{\alpha d_k-d_{k+1}}{\tau}\in A x_{k+1}.
$$

固定任意 $z\in Z$，记 $e_k=x_k-z,\phi_k=\|e_k\|^2$。由预解图关系和 $0\in Az$，应用单调性得 $\langle y_k-x_{k+1},e_{k+1}\rangle\ge0$。因此将 $y_k-z=(y_k-x_{k+1})+e_{k+1}$ 展开平方并利用 $y_k-x_{k+1}=\alpha d_k-d_{k+1}$，得

$$
\|e_{k+1}\|^2+\|d_{k+1}-\alpha d_k\|^2\le\|y_k-z\|^2 .
$$

外推点平方距离的精确恒等式为

$$
\|y_k-z\|^2=(1+\alpha)\phi_k-\alpha\phi_{k-1}
+\alpha(1+\alpha)\|d_k\|^2 .
$$

该等式由 $2\langle e_k,d_k\rangle=\phi_k-\phi_{k-1}+\|d_k\|^2$ 导出。展开左侧的位移组合，实际上先得到 $\phi_{k+1}\le(1+\alpha)\phi_k-\alpha\phi_{k-1}+\alpha\|d_k\|^2-\|d_{k+1}\|^2+2\alpha\langle d_k,d_{k+1}\rangle$。再用 $2\alpha\langle d_k,d_{k+1}\rangle\le\alpha(\|d_k\|^2+\|d_{k+1}\|^2)$，得到

$$
\phi_{k+1}\le(1+\alpha)\phi_k-\alpha\phi_{k-1}
+2\alpha\|d_k\|^2-(1-\alpha)\|d_{k+1}\|^2 .
$$

需保留惯性外推产生的历史项，才能建立后续的可和性估计。

## 179.2 正定历史能量与残差估计

定义

$$
E_k(z)=\phi_k-\alpha\phi_{k-1}+2\alpha\|d_k\|^2
=(1-\alpha)\|e_k\|^2+2\alpha\langle e_k,d_k\rangle+\alpha\|d_k\|^2.
$$

由 $|2\alpha\langle e,d\rangle|\le2\alpha\|e\|^2+\alpha\|d\|^2/2$，得到

$$
(1-3\alpha)\|e_k\|^2+\tfrac\alpha2\|d_k\|^2
\le E_k(z)\le(1+\alpha)\|e_k\|^2+\tfrac{3\alpha}{2}\|d_k\|^2.
$$

因 $0<\alpha<1/3$，下界和上界的系数均为正。将上一节递推移项，并按定义把相邻位移范数平方纳入能量，得到以下能量下降式。该式可以取等号，因而只表明能量非增，不能断言任意非零误差下一步必严格减少。

$$
\boxed{E_{k+1}(z)+(1-3\alpha)\|d_{k+1}\|^2\le E_k(z).}
$$

因此 $E_k(z)$ 单调趋于非负极限，位置及相邻位移有界，且

$$
\sum_{k=0}^\infty\|d_{k+1}\|^2\le E_0(z)/(1-3\alpha).
$$

相应图元素 $w_{k+1}$ 也趋于0，并且对任意 $N\ge1$ 有

$$
\sum_{k=0}^{N-1}\|w_{k+1}\|^2
\le\frac{2}{\tau^2}\left[
\frac{(1+\alpha^2)E_0(z)}{1-3\alpha}+\alpha^2\|d_0\|^2\right] .
$$

这是由平方范数的两项上界和速度平方可和性直接得出。因此前 $N$ 个新图点中最小图残差范数至多为整个右端（含系数 $2/\tau^2$）的平方根乘 $N^{-1/2}$；实际每个图残差可从相邻三次位置计算。这里只给择优残差界，不能直接当成最后一步的位置误差率。

## 179.3 弱收敛及强单调情形的几何收敛

由 $d_k\to0$ 和 $E_k(z)\to\ell_z$，得 $\phi_k-\alpha\phi_{k-1}\to\ell_z$。一般若 $u_k=\alpha u_{k-1}+r_k$、$0<\alpha<1$、$r_k\to r$，令 $v_k=u_k-r/(1-\alpha)$，则 $v_k=\alpha v_{k-1}+(r_k-r)$。对任意 $\eta>0$，取 $m$ 使 $|r_k-r|\le(1-\alpha)\eta$ 对 $k>m$ 成立。反复代入得 $|v_n|\le\alpha^{n-m}|v_m|+\eta(1-\alpha^{n-m})$，故 $\limsup_n|v_n|\le\eta$，再令 $\eta\downarrow0$，得 $u_k\to r/(1-\alpha)$。应用于 $\phi_k$，知对每个 $z\in Z$ 距离平方均收敛。

由有界性可选取弱收敛子列。对任意弱收敛子列 $x_{k_j}\rightharpoonup\bar x$，相应图元素 $w_{k_j}\to0$，对所有 $(u,v)\in\operatorname{gra}A$ 的单调不等式 $\langle w_{k_j}-v,x_{k_j}-u\rangle\ge0$ 取极限，得 $(\bar x,0)$ 与整个算子图单调相容；由极大单调性得 $\bar x\in Z$。若有两个弱聚点 $p,q\in Z$，两距离平方之差

$$
\|x_k-p\|^2-\|x_k-q\|^2
=2\langle x_k,q-p\rangle+\|p\|^2-\|q\|^2
$$

左端具有极限，沿弱收敛于 $p,q$ 的子列，右端分别趋于 $-\|p-q\|^2$ 与 $+\|p-q\|^2$，故 $p=q$。若整序列不弱收敛于 $p$，可取线性连续泛函及子列，使泛函值与 $p$ 处的值保持正距离；由有界性该子列还有弱收敛子列，极限必为 $p$，矛盾。因此主定理的范围 $0<\alpha<1/3$ 下弱收敛成立。未正则化的固定参数算法在临界 $\alpha=1/3$ 也可另行证明弱收敛：保留179.1节交叉项的精确恒等式 $2\langle d_k,d_{k+1}\rangle=\|d_k\|^2+\|d_{k+1}\|^2-\|d_{k+1}-d_k\|^2$，得 $E_{k+1}+(1-3\alpha)\|d_{k+1}\|^2+\alpha\|d_{k+1}-d_k\|^2\le E_k$。此外 $E_k=(1-2\alpha)\|e_k\|^2+\alpha\|e_k+d_k\|^2$，在临界值仍正定并控制两个分量，故 $(x_k)$ 有界且 $d_{k+1}-d_k\to0$。令 $M=\sup_k\|x_k\|<\infty$，对任一固定正整数 $m$ 有 $\|m d_k-(x_{k+m}-x_k)\|\le\sum_{j=1}^m\|d_k-d_{k+j}\|\to0$，从而 $\limsup_k\|d_k\|\le2M/m$；令 $m\to\infty$ 得 $d_k\to0$。于是图元素趋零、对每个零点的能量极限及平方距离极限照前证明成立，也得到全序列弱收敛。这个端点论证不提供第2节含 $(1-3\alpha)^{-1}$ 的可和性和择优速率，也不直接推广后面的几何收缩因子或动态正则化定理。

若还假设 $A$ 为 $\mu$-强单调（$\mu>0$），则零点唯一，且第1节的平方距离不等式左端可增加 $2\tau\mu\|e_{k+1}\|^2$，因为 $\langle y_k-x_{k+1},e_{k+1}\rangle\ge\tau\mu\|e_{k+1}\|^2$。因此

$$
E_{k+1}+(1-3\alpha)\|d_{k+1}\|^2+2\tau\mu\|e_{k+1}\|^2\le E_k.
$$

用历史能量上界，令

$$
\gamma_\mu=\min\left\{\frac{2\tau\mu}{1+\alpha},\frac{2(1-3\alpha)}{3\alpha}\right\},\qquad
q_\mu=(1+\gamma_\mu)^{-1/2}.
$$

即得 $\sqrt{E_{k+1}}\le q_\mu\sqrt{E_k}$。位置误差与相邻位移均按同一几何因子受控，例如 $\|x_k-z\|\le q_\mu^k\sqrt{E_0/(1-3\alpha)}$。这是无须算子图具有 Lipschitz 性的强单调情形下的收敛估计；$\alpha=0$ 的普通近端点算法可直接用单位置预解收缩，不必引入退化历史范数。

## 179.4 旋转算例的精确惯性稳定性边界

将实平面等同于复平面，$A x=i\omega x$，$\omega>0$。因为 $\langle i\omega(x-y),x-y\rangle=0$（取实内积），算子单调；$I+\tau A$ 对 $\tau>0$ 可逆，故由 Minty 条件极大单调，唯一零点为0。设 $t=\tau\omega$。惯性方程为

$$
(1+it)x_{k+1}=(1+\alpha)x_k-\alpha x_{k-1}.
$$

对 $0<\alpha<1$，特征多项式为 $(1+it)r^2-(1+\alpha)r+\alpha=0$，$t=0$ 时两根为1和 $\alpha$。考虑在0附近趋于1的根，用显式二次公式

$$
r(t)=\frac{1+\alpha+\sqrt{(1-\alpha)^2-4i\alpha t}}{2(1+it)}
$$

选择其中的局部连续分支，平方根在 $t=0$ 取正值 $1-\alpha$，故可作 Taylor 展开。设 $r(t)=1+c_1t+c_2t^2+O(t^3)$，代入多项式得到

$$
(1-\alpha)c_1+i=0,\qquad
(1-\alpha)c_2+c_1^2+2ic_1=0.
$$

故 $c_1=-i/(1-\alpha)$，$c_2=(2\alpha-1)/(1-\alpha)^3$，从而

$$
\boxed{|r(t)|^2=1+\frac{3\alpha-1}{(1-\alpha)^3}t^2+O(t^3).}
$$

若 $1/3<\alpha<1$，上述二阶系数为正，故充分小的正 $t$ 给 $|r(t)|>1$；选择 $x_{-1}=r(t)^{-1},x_0=1$，由递推归纳知 $x_k=r(t)^k$，从而发散。这证明一般极大单调算子的统一惯性范围不能扩大到任意大于 $1/3$ 的值。对本旋转例还可以确定整个参数区域的稳定性边界。将多项式首一化 $r^2+ar+b$，其中 $a=-(1+\alpha)/(1+it),b=\alpha/(1+it)$，故 $|b|<1$。对于二根 $u,v$，记 $U=|u|,V=|v|$，则 $a-\overline a b=-u(1-|v|^2)-v(1-|u|^2)$。若 $U,V<1$，三角不等式给 $|a-\overline a b|\le(U+V)(1-UV)<(1+UV)(1-UV)=1-|b|^2$。若 $U\ge1$，交换根的标号可设 $V<1$，逆三角不等式给 $|a-\overline a b|\ge(U+V)(1-UV)\ge1-|b|^2$，且 $U>1$ 时严格大于；若 $U=1$，两式中含 $1-U^2$ 的项为零，恰为等号。由此两根模均小于1当且仅当 $|a-\overline a b|<1-|b|^2$。代入上述 $a,b$ 后，等价于 $(1+t^2-\alpha^2)^2>(1+\alpha)^2[(1-\alpha)^2+t^2]$；左右之差为 $t^2[t^2+(1+\alpha)(1-3\alpha)]$。所以对 $t>0,0<\alpha<1$，从所有初始历史均收敛于0当且仅当 $t^2>(1+\alpha)(3\alpha-1)$（包括 $\alpha\le1/3$ 的所有正 $t$）。在正的等号边界有单位模根，不保证收敛；小于该边界有模大于1的根。因判别式 $(1-\alpha)^2-4i\alpha t\ne0$，两根不重复，线性递推的一般解是二根幂的线性组合，故根模判别确实决定所有初始历史的收敛性。该精确边界仅针对本旋转算子。

![旋转算例的惯性稳定性区域](assets/ch179-inertial-rotation-stability.svg)

图179.1　二维旋转算例在 $0<\alpha<1$、$t>0$ 的精确稳定性边界。青色区域内所有初始历史均收敛，橙色区域存在发散历史，正值等号曲线上存在单位模特征根。

## 习题

<div data-mb-exercise="ch179-ex01">

从预解图条件推导外推平方恒等式和惯性速度递推，不假设 $A$ 的单值性或 Lipschitz 性。

</div>

<div data-mb-exercise="ch179-ex02">

建立正历史能量的双侧界、下降式及前 $N$ 步择优图残差的显式 $N^{-1/2}$ 界。

</div>

<div data-mb-exercise="ch179-ex03">

严格证明整个序列弱收敛，说明平方距离极限与弱聚点唯一性在论证中的各自作用。

</div>

<div data-mb-exercise="ch179-ex04">

若 $A$ 强单调，推导历史范数几何率及位置、相邻位移的误差界。给出 $\tau\mu=1/2,\alpha=1/4$ 的显式 $q_\mu$。

</div>

<div data-mb-exercise="ch179-ex05">

对平面旋转算子从特征多项式求根的前两阶展开，证明任意 $1/3<\alpha<1$ 均可选足够小 $t>0$ 使某初始历史发散。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十九章)
