# 第五十二章　周期标量波动方程的多辛盒式如何变成一个守能中点步，它的相位误差有多大

上一章的局部多辛通量并不等于能量守恒。为了理解二者之间的联系，本章考察一个抽象线性周期偏微分方程。先把二阶方程写成三变量多辛方程，再在奇节点网格上严格消去辅助变量，就得到一个有理的空间差分和隐式中点时间步。由此既能证明精确守能，也能求出每个离散 Fourier 模态的相速度。

## 52.1 三变量多辛表达

取 $c>0$，周期标量函数 $u(t,x)$ 满足

$$
 u_{tt}=c^2u_{xx}.
 \tag{52.1}
$$

定义 $p=u_t$ 与 $q=-c^2u_x$，令 $z=(u,p,q)^T$，以及

$$
 K=\begin{pmatrix}0&-1&0\\1&0&0\\0&0&0\end{pmatrix},
 \qquad
 L=\begin{pmatrix}0&0&-1\\0&0&0\\1&0&0\end{pmatrix},
 \qquad S(z)=\frac12(p^2-q^2/c^2).
$$

直接逐行比较 $Kz_t+Lz_x=\nabla S(z)$ 得到

$$
 -p_t-q_x=0,\qquad u_t=p,\qquad u_x=-q/c^2.
 \tag{52.2}
$$

消去 $p,q$ 得 (52.1)。反过来每个光滑的 (52.1) 解都可按上述定义生成满足 (52.2) 的解。这里 $K,L$ 都是退化的反对称矩阵，但上一章局部多辛等式仍然成立。

## 52.2 周期行上的空间中点导数

将周期区间均分成 $J$ 段，$h>0$ 是空间步长，令平移算子 $E$ 满足 $(Ea)_j=a_{j+1}$，指标模 $J$。沿用上一章记号，则

$$
 \mu_x=(I+E)/2,\qquad \delta_x=(E-I)/h.
$$

设 $J$ 为奇数，空间平均 $\mu_x$ 可逆（上一章的交替核检验）。于是定义

$$
 D_h=\mu_x^{-1}\delta_x
     =\frac2h(I+E)^{-1}(E-I).
 \tag{52.3}
$$

对离散实内积 $\langle a,b\rangle_h=h\sum_j a_jb_j$，$E^*=E^{-1}$。所以

$$
 D_h^*=\frac2h(E^{-1}-I)(I+E^{-1})^{-1}
       =-\frac2h(E-I)(I+E)^{-1}=-D_h.
 \tag{52.4}
$$

这表明即使 $D_h$ 写成隐式相邻关系，它仍严格反对称。对复 Fourier 向量 $e_j=e^{ij\theta}$，其中 $\theta=2\pi k/J$ 取主值于 $(-\pi,\pi)$，有

$$
 D_he=i\kappa_h(\theta)e,\qquad
 \kappa_h(\theta)=\frac2h\tan(\theta/2).
 \tag{52.5}
$$

因此低频时 $\kappa_h=\theta/h+O(\theta^3/h)$。偶数 $J$ 则含有 $\theta=\pi$ 的交替向量，不能直接作 (52.3) 的消元。

## 52.3 盒式消元及一致初始约束

将 (52.2) 作上一章的盒式离散，利用空间和时间算子交换性，左乘 $\mu_x^{-1}$，得到

$$
 \delta_t u=\mu_t p,\qquad
 \delta_t p=-D_h\mu_t q,\qquad
 \mu_t q=-c^2D_h\mu_t u.
 \tag{52.6}
$$

最后一式并不单独要求每一行的 $q=-c^2D_hu$，而只要求相邻两行的约束残差平均为零。确切地说，令 $r^n=q^n+c^2D_hu^n$，则

$$
 r^{n+1}=-r^n.
 \tag{52.7}
$$

若初始辅助变量取一致值 $q^0=-c^2D_hu^0$，就逐行保持该约束。将第三式代入第二式，不论残差是否为零，均得到 $u,p$ 的唯一闭合系统

$$
 \boxed{\delta_t u=\mu_t p,\qquad
        \delta_t p=c^2D_h^2\mu_t u.}
 \tag{52.8}
$$

这正是半离散线性系统 $u'=p,\ p'=c^2D_h^2u$ 的隐式中点时间积分。消元可进一步写成

$$
 \left(I-\frac{\tau^2c^2}{4}D_h^2\right)u^{n+1}
 =\left(I+\frac{\tau^2c^2}{4}D_h^2\right)u^n+\tau p^n.
 \tag{52.9}
$$

由 (52.4) 知 $-D_h^2=D_h^*D_h$ 非负，故左侧矩阵严格正定，任意 $\tau>0$ 都可唯一求出 $u^{n+1}$，再由第一式求 $p^{n+1}$，并用 (52.7) 恢复 $q^{n+1}$。

## 52.4 精确离散能量与零模态

定义二次量

$$
 {\cal E}^n=\frac12\left(\|p^n\|_h^2+c^2\|D_hu^n\|_h^2\right).
 \tag{52.10}
$$

按离散乘积规则和 (52.8)，

$$
 \begin{aligned}
 \delta_t{\cal E}
 &=\langle\mu_t p,\delta_t p\rangle_h
       +c^2\langle D_h\mu_t u,D_h\delta_t u\rangle_h\\
 &=c^2\langle\mu_t p,D_h^2\mu_t u\rangle_h
       +c^2\langle D_h\mu_t u,D_h\mu_t p\rangle_h=0.
 \end{aligned}
$$

最后一步是 $D_h$ 的反对称性。故 $\cal E$ 任意时间步都精确保持。对一致辅助变量，第二项亦可写为 $\|q\|_h^2/c^2$。

常量 $u$ 属于 $D_h$ 的核，因而 (52.10) 不是整个 $(u,p)$ 空间的范数平方。常量模态满足 $p^{n+1}=p^n,\ u^{n+1}=u^n+\tau p^n$；当平均速度非零，位移平均值可以线性增长，但不违反守能。对零平均位移与速度的子空间，能量才是正定二次型，(52.8) 在该范数下等距稳定。结论不包含偶节点交替模态，也未给出任意非线性多辛方盒的能量保持性。

## 52.5 模态相位：空间偏差与时间偏差的竞争

对 $\theta\ne0$ 的 Fourier 模态，(52.8) 约化为二维线性振子，其中系数矩阵

$$
 A_\theta=\begin{pmatrix}0&1\\-c^2\kappa_h^2&0\end{pmatrix}
$$

的特征值是 $\pm ic\kappa_h$。隐式中点的放大矩阵为 $(I-\tau A_\theta/2)^{-1}(I+\tau A_\theta/2)$，两个特征值均在单位圆上：

$$
 \frac{1\pm i\tau c\kappa_h/2}{1\mp i\tau c\kappa_h/2}
 =\exp\left(\pm 2i\arctan(\tau c\kappa_h/2)\right).
$$

令 $\lambda=c\tau/h$。数值模式 $e^{ij\theta+in\Omega}$ 的无量纲时间相位满足

$$
 \boxed{\Omega=\pm2\arctan\left(\lambda\tan(\theta/2)\right).}
 \tag{52.11}
$$

时间步无论多大，非零模式的两个放大因子都恰为单位模长。但相位通常不准确。对固定 $\lambda$ 展开正号分支：

$$
 \begin{aligned}
 2\arctan(\lambda\tan(\theta/2))
 &=2\left[\lambda\left(\frac\theta2+\frac{\theta^3}{24}\right)
        -\frac{\lambda^3\theta^3}{24}\right]+O(\theta^5)\\
 &=\lambda\theta+\frac{\lambda(1-\lambda^2)}{12}\theta^3+O(\theta^5).
 \end{aligned}
 \tag{52.12}
$$

精确方程的相位为 $\pm\lambda\theta$，所以空间改动产生的超前与中点步的滞后在 $\lambda=1$ 时恰好抵消。此时 $\arctan(\tan(\theta/2))=\theta/2$，所有主值离散模式的数值相位准确。但这不意味着任意连续初始函数经采样都严格演进：若有未解析高频，则可能混叠；此外模态速度与位移的离散特征向量依赖于 $\kappa_h$，一般不同于连续系统的对应特征向量。因此应将此性质精确理解为离散放大谱的相位准确性。

## 习题

<div data-mb-exercise="ch52-ex01">

**练习 52.1。** 用空间平移 $E$ 的伴随恒等式独立导出 $D_h^*=-D_h$，并说明为何 $-D_h^2$ 是非负算子。

</div>

<div data-mb-exercise="ch52-ex02">

**练习 52.2。** 如果初始约束残差 $r^0$ 非零，求 $r^n$，并判断它是否影响 (52.8) 的 $u,p$ 演化。

</div>

<div data-mb-exercise="ch52-ex03">

**练习 52.3。** 在周期奇节点网格上，取 $J=5$ 的 $k=1$ 模态及 $\lambda=1/2$。求该模式的正号时间相位与放大因子模长，并说明与精确相位相比超前还是滞后。

</div>

<div data-mb-exercise="ch52-ex04">

**练习 52.4。** 证明 $\lambda=1$ 给出每个主值模式的准确相位，并用非零解析模式解释为何初值 $(u,p)$ 一般仍不沿准确的连续特征向量演进。

</div>

<div data-mb-exercise="ch52-ex05">

**练习 52.5。** 对初始常量行 $u_j^0=2,\ p_j^0=3,\ q_j^0=0$，求第 $n$ 行三个未知量以及整个周期能量（区间长度为 $Jh$）。

</div>

[查看本章题解](SOLUTIONS.md#第五十二章)
