# 第二十六章　扩散系数在零处退化，为什么有限连通网格上的偏差仍可指数下降

上一章已经证明非线性共享通量的隐式推进存在唯一、保正、守恒并耗散凸熵。若通量势是非负变量的 $m$ 次方，$m>1$，直接用函数差的斜率下界来估计扩散强度似乎会失败，因为 $m u^{m-1}$ 在零处为零。本章从相邻差的积分 Cauchy 不等式建立一个离散链式估计，把耗散写成变换变量的平方差。再借有限图的谱隙与正的守恒均值，证明半离散演化及每一步隐式推进都有明确的平方偏差收缩，不需要假定所有初始值都有严格正的点态下界。

## 26.1　有限图谱隙与一个正均值

仍采用第二十五章的 $M,L,c_{ij},\mu_i$。假设正权边构成有限连通图。记 $W=\sum_i\mu_i$，$\bar v=W^{-1}\sum_i\mu_i v_i$。定义加权谱隙
$$
 \lambda_*=\min_{\langle z,\mathbf1\rangle_M=0,\ \|z\|_M=1}
                         z^\mathsf TLz .
 \tag{26.1}
$$
以下假定至少两个节点。有限维零均值单位球为紧集，$L$ 半正定，零能量仅在常向量上取得，故 $\lambda_*>0$。对任意 $v$，
$$
 v^\mathsf TLv\ge\lambda_*\|v-\bar v\mathbf1\|_M^2 .
 \tag{26.2}
$$

取 $m>1$、非负目标状态 $u$。我们关心分量 $u_i^m$ 形成的扩散势，并记
$$
 \rho=\frac{m+1}{2}>1,\qquad
 \kappa_m=\frac{4m}{(m+1)^2}.
$$
注意 $\rho$ 是这里的幂次，并非物理密度的记号。

## 26.2　退化的边耗散仍能控制变换后的差

**引理 26.1（两个非负数的离散链式不等式）。** 对任意 $a,b\ge0$，
$$
 (a-b)(a^m-b^m)\ge
        \kappa_m(a^\rho-b^\rho)^2 .
 \tag{26.3}
$$
常数 $\kappa_m$ 不能在全部非负数对上统一增大。

**证明。** 由于交换 $a,b$ 不改变两侧，不失一般性 $a>b\ge0$。由积分公式和 Cauchy 不等式，
$$
 \begin{aligned}
 (a^\rho-b^\rho)^2
 &=\rho^2\left(\int_b^a s^{\rho-1}ds\right)^2\\
 &\le \rho^2(a-b)\int_b^a s^{2\rho-2}ds
 =\frac{\rho^2}{m}(a-b)(a^m-b^m),
 \end{aligned}
$$
因为 $2\rho-2=m-1$；移项得到 (26.3)，$a=b$ 时两侧均零。对固定 $b>0$ 令 $a\to b$ 且 $a\ne b$，比值 $(a-b)(a^m-b^m)/(a^\rho-b^\rho)^2$ 趋 $m b^{m-1}/(\rho^2 b^{2\rho-2})=\kappa_m$，证明统一常数锐。$\square$

在全图上将每条边乘 $c_{ij}$ 后相加，得到
$$
 u^\mathsf T L(u^m)\ge\kappa_m (u^\rho)^\mathsf TL(u^\rho).
 \tag{26.4}
$$
若所有节点均有统一正下界，也可以用原变量上的点态最小斜率；但 (26.4) 在包含零值的初始数据上依然成立。

为了把右侧转回原变量方差，不必从 $\overline{u^\rho}$ 强行减去 $\bar u^\rho$ 并声称它们相同。需要使用一个加权协方差关系。

**引理 26.2（正均值控制变换方差）。** 对任意非负向量 $u$，若其加权均值 $\bar u>0$，则对 $\rho>1$，
$$
 \|u^\rho-\overline{u^\rho}\mathbf1\|_M
       \ge \bar u^{\rho-1}\|u-\bar u\mathbf1\|_M .
 \tag{26.5}
$$

**证明。** 对任意 $s\ge0$ 和 $a>0$，
$$
 (s^\rho-a^\rho)(s-a)\ge a^{\rho-1}(s-a)^2 .
$$
若 $s=a$ 等号显然成立；若 $s<a$，由 $s^\rho\le a^{\rho-1}s$ 得 $a^\rho-s^\rho\ge a^{\rho-1}(a-s)$；若 $s>a$，则 $s^\rho\ge a^{\rho-1}s$ 给同样的差斜率下界。取 $a=\bar u$，逐节点乘 $\mu_i$ 再相加，利用 $\sum_i\mu_i(u_i-\bar u)=0$，
$$
 \langle u^\rho-\overline{u^\rho}\mathbf1,u-\bar u\mathbf1\rangle_M
 =\sum_i\mu_i(u_i^\rho-\bar u^\rho)(u_i-\bar u)
 \ge\bar u^{\rho-1}\|u-\bar u\mathbf1\|_M^2.
$$
若最后的范数为零无需更多证明；否则由 Cauchy 不等式除以它即得 (26.5)。$\square$

将 (26.2)、(26.4) 与 (26.5) 合并，得到本章核心耗散界
$$
 u^\mathsf T L(u^m)
   \ge \kappa_m\lambda_*\bar u^{m-1}
                    \|u-\bar u\mathbf1\|_M^2 .
 \tag{26.6}
$$
在固定正均值下，这一界不依赖 $\min_i u_i$；它由整体图连通性弥补了个别低密度节点的退化。

## 26.3　连续时间与任意步长隐式时间的方差下降

考虑有限维半离散演化
$$
 M\dot u+L\Phi(u)=0,\qquad
 \Phi(s)=\operatorname{sgn}(s)|s|^m,\quad m>1,
 \tag{26.7}
$$
并给非负初值 $u(0)=f$。右端在全空间局部 Lipschitz（$\Phi$ 连续可微），由 Picard 定理有唯一局部解。最大值在任意取到它的坐标上的导数非正，最小值在任何取到它的坐标上的导数非负，这是由 $\Phi$ 单调以及边权非负直接代入方程。有限个连续可微函数的最大、最小在紧时间段上局部 Lipschitz，其导数几乎处处等于某个取极值坐标的导数，于是最大值不增、最小值不减。因此解被初值的值域有界盒控制，可以延拓到全体 $t\ge0$，且一直非负。对方程求加权总和，均值 $\bar f$ 恒定。

定义
$$
 \mathcal V(u)=\tfrac12\|u-\bar f\mathbf1\|_M^2.
$$
隐式时间步仍记 $S_\tau$，取序列 $u^{n+1}=S_{\tau_n}u^n$，$\tau_n>0$；上一章已保证非负、质量守恒和唯一可解。

**定理 26.3（退化扩散的全局方差收缩）。** 若 $\bar f>0$，定义
$$
 \gamma=2\kappa_m\lambda_*\bar f^{m-1}>0.
 \tag{26.8}
$$
则连续时间满足 $\mathcal V(u(t))\le e^{-\gamma t}\mathcal V(f)$；隐式时间推进满足
$$
 \mathcal V(u^n)\le
       \prod_{j=0}^{n-1}(1+\gamma\tau_j)^{-1}\mathcal V(u^0),
 \tag{26.9}
$$
其中 $u^0=f$。如 $\bar f=0$，非负初值只能恒为零，二者均保持零解。

**证明。** 在连续演化上，均值常定且 $\mathbf1^\mathsf TL=0$，故
$$
 \frac d{dt}\mathcal V(u(t))
 =(u-\bar f\mathbf1)^\mathsf TM\dot u
 =-u^\mathsf TL(u^m)\le-\gamma\mathcal V(u(t)).
$$
乘以 $e^{\gamma t}$ 积分即得第一结论。对隐式步，令 $f_0=u^n,u=u^{n+1},\tau=\tau_n$，两者有共同均值。由平方范数恒等式，
$$
 \mathcal V(u)-\mathcal V(f_0)
 =\langle u-\bar f\mathbf1,u-f_0\rangle_M
                  -\tfrac12\|u-f_0\|_M^2
 =-\tau u^\mathsf TL(u^m)-\tfrac12\|u-f_0\|_M^2
 \le-\gamma\tau\mathcal V(u).
$$
整理为 $(1+\gamma\tau)\mathcal V(u)\le\mathcal V(f_0)$，逐步相乘即 (26.9)。零均值情形由正权与非负性直接推出 $f=0$，唯一性给恒零。$\square$

例如固定时间步 $\tau>0$ 时，$n\to\infty$ 的方差以几何速度衰减。若允许变步长，只要 $\sum_n\tau_n=\infty$，仍可由 (26.9) 推出趋向共同均值：若无穷多个步长至少一，则 $\sum_j\log(1+\gamma\tau_j)=\infty$；否则从某步起 $\tau_j<1$，用 $\log(1+\gamma s)\ge s\log(1+\gamma)$ 对 $0\le s\le1$ 的凹性下界得到同一结论。

这个速度系数不是所有图和数据上的最佳精确指数。围绕正均值作小振幅线性化时，$\Phi'(\bar f)=m\bar f^{m-1}$，原变量的低频模态有局部衰减系数 $m\bar f^{m-1}\lambda_*$；平方振幅的领先衰减指数为该值的二倍。式 (26.8) 的优势是它不依赖小振幅，也不需要最低初始浓度为正。对于细化图，若欲建立统一时间衰减，仍要单独控制图谱隙、权重以及离散化条件。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　三次扩散的边不等式。** 取 $m=3$，写出 (26.3)，直接将两侧之差因式分解，验证其非负。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　两个不同单元权的谱隙。** 两个节点的权为 $\mu_1,\mu_2>0$，唯一正边权 $c>0$。求 (26.1) 的精确值。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　两点平方扩散的直接方差证据。** 取 $\mu_1=\mu_2=c=1,m=2$，且初值总量为二。用 (26.8) 算保证的方差指数，再直接令 $u=(1+h,1-h)$（$|h|\le1$）求真实方差指数，比较二者。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　变步长能否只依靠步数无限多。** 对满足 (26.9) 的推进，证明 $\sum_n\tau_n=\infty$ 足以保证方差趋零；再给出一列正步长 $\sum_n\tau_n<\infty$，说明仅凭 (26.9) 无法推出长期方差趋零。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　逐步守恒下的额外耗散。** 在定理26.3的隐式步计算中，不丢弃最后的平方差项，推出 $\sum_{n\ge0}\|u^{n+1}-u^n\|_M^2\le2\mathcal V(u^0)$，说明该估计是否要求固定步长。

</div>

[查看本章题解](SOLUTIONS.md#第二十六章)
