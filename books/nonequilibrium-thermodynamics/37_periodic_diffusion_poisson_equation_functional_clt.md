# 第三十七章　周期扩散的有效方差之外，整条长时间轨迹是否也趋于 Brownian 运动

上一章用有界修正坐标将周期扩散的中心化位移化为一个连续鞅，并计算从定常相位出发的长时间方差。要证明扩散尺度下真正的 Gaussian 极限，仅知道鞅的平方期望仍不够：它的随机二次变差必须集中到确定的线性时钟。本章借助同一个周期扩散生成元的 Poisson 方程，证明任意初始相位下的时间平均界，再通过鞅时间变换得到整个连续路径的函数中心极限定理。

## 37.1　以定常概率为中心的周期 Poisson 方程

沿用 (35.1)，$dX_t=b(X_t)dt+\sqrt{2D}dW_t$，$D>0$、$b$ 为 $C^1$ 的 $L$ 周期漂移。生成元记为 $\mathcal L=D\partial_x^2+b\partial_x$，$\Phi,\mathcal A,p_{\rm s},J_{\rm s}$ 使用 (35.3)–(35.5)。初始位置可以是任意确定值或独立于未来 Brownian 增量的随机值，不再限制为定常相位。

取连续周期函数 $h$，满足中心化条件 $\int_0^L h(x)p_{\rm s}(x)dx=0$。求周期 $\zeta$ 使
$$
 \mathcal L\zeta=h.
 \tag{37.1}
$$
$\zeta$ 的加法常数可任意，例如指定 $\int\zeta p_{\rm s}=0$。

**定理 37.1（周期 Poisson 方程的可解性）。** 在上述模型中，(37.1) 存在 $C^2$ 的周期解，唯一至一个加法常数；而 $h$ 关于 $p_{\rm s}$ 的均值为零正是必要条件。

**证明。** 若存在周期解，以定常密度 $p_{\rm s}$ 积分并分部积分，
$$
 \int_0^L h p_{\rm s}dx
 =\int_0^L(D\zeta''+b\zeta')p_{\rm s}dx
 =\int_0^L(bp_{\rm s}-Dp_{\rm s}')\zeta' dx
 =J_{\rm s}\int_0^L\zeta' dx=0,
$$
所以中心化必要。

反向令 $w=\zeta'$，求 $D w'+b w=h$，通解为
$$
 w(x)=e^{-\Phi(x)}
       \left[C+\frac1D\int_0^x e^{\Phi(y)}h(y)dy\right].
 \tag{37.2}
$$
若 $\mathcal A\ne0$，$w(L)=w(0)$ 恰给一个唯一的常数
$C=(D(e^{\mathcal A}-1))^{-1}\int_0^L e^\Phi h$。由于系数和右端周期，一阶 ODE 唯一性保证该解在全实轴周期。此时 $J_{\rm s}\ne0$，用上述定常积分计算（对 $w$ 分部积分）得 $0=\int h p_{\rm s}=J_{\rm s}\int w$，故 $\int_0^L w=0$，可以积分为周期 $\zeta$。

若 $\mathcal A=0$，则 $p_{\rm s}\propto e^\Phi$，给定 $\int h p_{\rm s}=0$ 恰使 $\int_0^L e^\Phi h=0$，因此 (37.2) 对任意 $C$ 已周期。通过选择 $C$ 使 $\int_0^L w=0$ 即可（$C$ 的积分系数 $\int e^{-\Phi}$ 严格正，故唯一）。两种情形最终都得到唯一的零平均周期导数 $w$，积分确定 $\zeta$ 至常数；其 $C^2$ 正则性由一阶方程及连续 $h$ 得出。证毕。

这个解法只用了一维积分和定常流的兼容条件。特别地，在非零净流时，导数的周期性和其零平均不是两个独立的额外限制：由给定中心化条件和定常净流可以得到后者。

## 37.2　任意初始相位下的量化时间平均

利用 (37.1) 的周期有界解及有界导数，Itô 公式给
$$
 \int_0^t h(X_s)ds
   =\zeta(X_t)-\zeta(X_0)
         -\sqrt{2D}\int_0^t \zeta'(X_s)dW_s .
 \tag{37.3}
$$

**命题 37.2（中心化周期时间平均的统一均方界）。** 对任意 $T>0$，
$$
 \mathbb E\sup_{0\le u\le1}\left|
      \frac1T\int_0^{Tu}h(X_s)ds\right|^2
 \le\frac{8\|\zeta\|_\infty^2}{T^2}
        +\frac{16D\|\zeta'\|_\infty^2}{T}.
 \tag{37.4}
$$
特别地，上述时间平均在 $u\in[0,1]$ 一致趋于零依概率。

**证明。** 在 (37.3) 中，第一项的绝对值至多 $2\|\zeta\|_\infty$，第二项记为鞅 $M_t^h=\sqrt{2D}\int_0^t\zeta'(X_s)dW_s$。由 Itô 等距及 $\zeta'$ 有界，
$\mathbb E(M_T^h)^2\le2DT\|\zeta'\|_\infty^2$。由平方可积鞅的 Doob 最大不等式，
$\mathbb E\sup_{0\le t\le T}|M_t^h|^2\le4\mathbb E |M_T^h|^2\le8DT\|\zeta'\|_\infty^2$。
现在对 (37.3) 两项之和平方使用 $(a+b)^2\le2a^2+2b^2$，取上确界再除以 $T^2$ 即得 (37.4)。右侧趋零，Markov 不等式给一致的概率收敛。整个推导中未使用初始相位的分布。证毕。

对未中心化的连续周期函数 $f$，取 $h=f-\int fp_{\rm s}$，便由 (37.4) 得其时间积分的统一概率极限：
$$
 \sup_{0\le u\le1}\left|\frac1T\int_0^{Tu}f(X_s)ds
                    -u\int_0^L fp_{\rm s}dx\right|\to0
 \quad\text{依概率}.
 \tag{37.5}
$$
这是比只拿固定终点时间平均更强的结论，下面用于整个长时间随机路径。

## 37.3　修正鞅的时钟集中到确定的线性函数

沿用 (36.4) 的 $g(x)=(L/Z)q_-(x)>0$ 和周期有界修正子 $\chi$，有 $\chi'=g-1$，且 $\mathcal L\chi=v-b$，$v=LJ_{\rm s}$。因此对于现在任意初始相位的过程都有
$$
 X_t-X_0-vt=M_t-[\chi(X_t)-\chi(X_0)],
 \qquad M_t=\sqrt{2D}\int_0^t g(X_s)dW_s .
 \tag{37.6}
$$
该鞅的随机二次变差
$$
 \langle M\rangle_t=2D\int_0^t g(X_s)^2ds
$$
事先依赖路径。定义 $D_* =D\int_0^L g^2 p_{\rm s}dx$，与定常情况下 (36.6) 完全相同，严格正。

**推论 37.3（统一的二次变差极限）。**
$$
 \sup_{0\le u\le1}\left|
       \frac{\langle M\rangle_{Tu}}{T}-2D_*u\right|
          \longrightarrow0\quad\text{依概率}.
 \tag{37.7}
$$
而且左侧的平方期望为 $O(T^{-1}+T^{-2})$。

**证明。** 将 (37.4) 用于 $h(x)=2D[g(x)^2-\int g^2p_{\rm s}]$，这是连续、周期且中心化的函数，故由定理37.1存在有界周期 Poisson 解。所求时钟差恰是该函数在相应时间上的积分除以 $T$，所以直接应用 (37.4)。证毕。

同样，取期望于 (37.6) 得 $\mathbb E(X_t-X_0)=vt+O(1)$（余项由修正子的有界性控制）。在方差中，鞅的平方期望为 $\mathbb E\langle M\rangle_t=2D_*t+O(\sqrt t+1)$，由 (37.7) 的均方估计得出；修正子差有界，交叉项由 Cauchy 不等式仅 $O(\sqrt t+1)$，均值修正也有界。因此任意初始相位仍满足 $\operatorname{Var}(X_t-X_0)/(2t)\to D_*$。下节进一步证明路径分布而不只是方差。

## 37.4　连续路径的扩散极限

**定理 37.4（周期扩散的函数中心极限定理）。** 定义连续路径
$$
 Z_T(u)=\frac{X_{Tu}-X_0-vTu}{\sqrt T},\quad0\le u\le1 .
$$
在连续函数空间 $C([0,1])$ 的一致范数拓扑中，
$$
 Z_T\ \Longrightarrow\ \sqrt{2D_*}\,B
 \qquad(T\to\infty),
 \tag{37.8}
$$
其中 $B$ 为标准 Brownian 运动。

**证明。** 由于 $g$ 在周期紧区间连续且严格正，其最小值严格正，因此 $\langle M\rangle_t\ge2D(\min g)^2t\to\infty$。此处使用连续局部鞅的 Dambis–Dubins–Schwarz 时间变换定理：从零开始且二次变差趋无穷的连续局部鞅可写成 $M_t=\mathcal B_{\langle M\rangle_t}$，其中 $\mathcal B$ 是相对于时间变换滤子的标准 Brownian 运动。这里满足上述全部条件。

令 $\mathcal B_T(s)=T^{-1/2}\mathcal B_{Ts}$，它对每个 $T$ 都具有标准 Brownian 运动的路径分布；记时钟 $A_T(u)=\langle M\rangle_{Tu}/T$。所以
$M_{Tu}/\sqrt T=\mathcal B_T(A_T(u))$。由 (37.7)，$A_T$ 在 $[0,1]$ 一致趋于确定函数 $\sigma^2u$ 依概率，其中 $\sigma^2=2D_*$。

不必假定 $\mathcal B_T$ 与 $A_T$ 相互独立，即可比较两种路径：任取常数 $K>\sigma^2$，限制到时钟最大值不超过 $K$ 的事件（其概率趋一）。若 $\sup_u|A_T(u)-\sigma^2u|\le\delta$，两种求值路径的最大差不超过
$$
 \sup_{\substack{s,r\in[0,K]\\ |s-r|\le\delta}}
            |\mathcal B_T(s)-\mathcal B_T(r)|.
$$
这个 Brownian 模度的分布对于所有 $T$ 都相同，并且随 $\delta\downarrow0$ 趋于零依概率（连续路径在紧区间均匀连续）。先用时钟收敛控制固定 $\delta$ 下的事件概率，再令 $\delta\downarrow0$，便知
$\sup_u|\mathcal B_T(A_T(u))-\mathcal B_T(\sigma^2u)|\to0$ 依概率。由于 $\mathcal B_T(\sigma^2u)$ 对每个 $T$ 都具有 $\sigma B_u$ 的路径分布，连续函数空间中的 Slutsky 定理给中心化鞅路径的所需弱收敛。

最后由 (37.6)，原中心化位移路径与鞅路径的差的上确界至多 $2\|\chi\|_\infty/\sqrt T\to0$。再用 Slutsky 即得 (37.8)。证毕。

所以对定常乃至任意初始相位，经过长时间中心化与平方根缩放，任意有限组时间点的联合分布和整个连续路径都趋于同一个有效 Brownian 模型。这里的论证依赖周期性、有界修正子、严格正扩散系数以及显式 Poisson 可解性，并没有把它直接推广到无周期的随机环境。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 对常漂移 $b(x)\equiv b_0$，写出 (37.2) 在 $b_0\ne0$ 时的周期初值常数；验证当 $h$ 平均为零，所得 $w$ 的周期积分也为零。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 当 $b=0$、$L=2\pi$、$h(x)=\cos x$ 时，求 (37.1) 的一个周期解，并将其范数代入 (37.4)。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 从 (37.6) 证明初始相位任意时 $\mathbb E(X_t-X_0)-vt$ 的绝对值至多 $2\|\chi\|_\infty$。再用 (37.7) 与 Cauchy 不等式说明有效方差极限与定常初值一致。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 若 $b$ 为常漂移，证明可取 $g\equiv1,\chi\equiv0$，此时随机时钟已经确定，并核对 (37.8) 对所有 $T>0$ 都有精确的路径分布相等。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 在定理37.4 的条件下求归一化单时刻位移的极限分布；对 $0\le u_1<u_2\le u_3<u_4\le1$，写出两个不相交时间段归一化位移增量的联合极限及极限协方差。

</div>
