# 第二十三章　残差到噪声水平就停，能不能不看真解也选好迭代数

如果数据噪声的范数至多为 $\delta$，真解送回前向模型时，本来就可能离观测有这么远。要求迭代继续把这段差缩小到零，反而可能迫使输出去解释噪声。本章把这一想法写成一个可以在运行中检查的停步规则，再证明它能达到上一章的源条件速率，而参数 $\nu$ 并不需要输入算法。

## 23.1 先核对会不会等到停步

仍用[上一章](22_landweber_spectral_filters_and_early_stopping.md)的设定，令 $C=AA^*$，$r_k^\delta=y^\delta-Ax_k^\delta$。由更新式直接得到
$$
 r_k^\delta=(I-\omega C)^ky^\delta .
 \tag{23.1}
$$
$0\le I-\omega C\le I$，所以残差范数不增。谱定理还说明它强趋于 $P_{\ker A^*}y^\delta$，因为标量乘子在正谱点趋零、在零点不变。$y=Ax^\dagger$ 在该核的正交补内，故残差极限的范数不超过 $\delta$。

固定已知噪声上界 $\delta>0$ 及常数 $\tau>1$。定义 Morozov 型差距停步
$$
 k_\delta=\min\{k\ge0:\|r_k^\delta\|\le\tau\delta\}.
 \tag{23.2}
$$
有限性来自 $\tau\delta$ 严格高于残差极限的上界。若初值已经通过，$k_\delta=0$，不应硬走一步。若 $\tau=1$，即使极限刚好为 $\delta$，有限步也可能始终在它上面；习题 23.3 给出一维输入的小例子。

## 23.2 早于哪一步无妨，先看数据空间的偏差

对精确数据，$r_k=y-Ax_k=AQ^k x^\dagger$。停止时由 (23.1) 和数据误差界，
$$
 \|AQ^{k_\delta}x^\dagger\|
 \le \|r_{k_\delta}^\delta\|+\|r_{k_\delta}^\delta-r_{k_\delta}\|
 \le(\tau+1)\delta.
 \tag{23.3}
$$
这还是数据空间里的界：若 $A$ 把高频削得很小，只靠它不能给出解空间误差。源条件正好能把这份小残差传回解空间。

**引理 23.1（乘幂插值）。** 设 $B\ge0$ 是有界自伴算子、$\nu>0$，则对任意 $v$，
$$
 \|B^\nu v\|
 \le \|v\|^{1/(2\nu+1)}
        \|B^{\nu+1/2}v\|^{2\nu/(2\nu+1)} .
 \tag{23.4}
$$

**证明。** 对 $v$ 的谱测度 $\mu_v$，范数平方为 $\int t^{2\nu}\,\mathrm d\mu_v(t)$。令 $\alpha=2\nu/(2\nu+1)$，把被积函数写成 $(t^{2\nu+1})^\alpha\cdot1^{1-\alpha}$，用 Hölder，再取平方根。$\square$

取 $x^\dagger=B^\nu w,\ \|w\|\le M$，$v=Q^{k_\delta}w$。有 $\|v\|\le M$；而
$\|B^{\nu+1/2}v\|=\|AQ^{k_\delta}x^\dagger\|$，因为 $\|B^{1/2}z\|=\|Az\|$。所以停步偏差被
$$
 \|Q^{k_\delta}x^\dagger\|
   \le M^{1/(2\nu+1)}((\tau+1)\delta)^{2\nu/(2\nu+1)}
 \tag{23.5}
$$
控制。即使很早停下，也不需要先证明 $k_\delta$ 有某个下界才能得到这条偏差估计。

## 23.3 用前一步没通过，限制追噪声走了多远

**定理 23.2（差距停步的源条件速率）。** 若 $x^\dagger=B^\nu w$、$\nu>0$、$\|w\|\le M$、$M>0$，且 $0<\delta\le M\omega^{-(\nu+1/2)}$，则
$$
 \|x_{k_\delta}^\delta-x^\dagger\|
 \le C_{\nu,\tau}\,M^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)},
 \tag{23.6}
$$
其中常数只依赖 $\nu,\tau$；停步本身不使用 $\nu$ 或 $M$。

**证明。** 偏差由 (23.5) 给出。对噪声，上一章的估计是 $\delta\sqrt{\omega k_\delta}$，在 $k_\delta=0$ 时为零。若 $k_\delta\ge2$，前一步没通过，故
$$
 (\tau-1)\delta<
 \|r_{k_\delta-1}\|
 =\|B^{\nu+1/2}Q^{k_\delta-1}w\|
 \le M\left(\frac{\nu+1/2}{e\omega(k_\delta-1)}\right)^{\nu+1/2}.
$$
第一项用 $\|r_j^\delta-r_j\|\le\delta$，最后一项是上一章同一个最大化，不过幂次变成 $\nu+1/2$。解出 $k_\delta$ 后得到
$$
 \omega k_\delta\le\omega+
 \frac{\nu+1/2}{e}\left(\frac{M}{(\tau-1)\delta}\right)^{1/(\nu+1/2)}.
 \tag{23.7}
$$
若 $k_\delta=0,1$ 同一个上界也成立。取平方根乘 $\delta$，第二项的幂次恰为 (23.6)；第一项 $\delta\sqrt\omega$ 由 $\delta\le M\omega^{-(\nu+1/2)}$ 也可并入。$\square$

这一方法用到的是可解释的噪声上界，以及前向算子本身的尺度。若严重低报噪声，左零空间的不可解释分量可能使任何步数都过不了 (23.2)；若高报噪声，则会更早停而漏掉信息。也不能只看最后一份残差作为精确解误差证书：数据空间与解空间之间那道差，仍由 (23.4) 背后的源条件桥接。

## 习题

<div data-mb-exercise="ch23-ex01">

**23.1　零步通过时，真解能有多大。** 若 $k_\delta=0$，并有 $x^\dagger=B^\nu w$、$\|w\|\le M$，直接用插值界估计 $\|x^\dagger\|$，而不计算任何迭代点。

</div>

<div data-mb-exercise="ch23-ex02">

**23.2　实际做一次残差停机。** 设 $Ax=(x/2,0)$、$x\in\mathbb R$、$\omega=1$、$y=(1,0)$、$y^\delta=(1,1/4)$、$\delta=1/4$、$\tau=2$。求第一次满足 (23.2) 的步数与该步的 $x_k^\delta$。

</div>

<div data-mb-exercise="ch23-ex03">

**23.3　松弛因子为什么不能总取一。** 对 $Ax=(x/2,0)$、$\omega=1$、$y=(1,0)$、$y^\delta=(1,\delta)$，其中 $\delta>0$，证明若取 $\tau=1$，没有有限步过关，尽管噪声上界精确无误。

</div>

<div data-mb-exercise="ch23-ex04">

**23.4　一个本征方向能否取到插值界的等号。** 若 $Bv=tv$、$t>0$，将 (23.4) 两边算出来。哪条证据说明在这个方向上，只有数据空间剩余量的上界还是不够？

</div>

<div data-mb-exercise="ch23-ex05">

**23.5　上报的噪声提高了，什么时候会停。** 对同一份 $y^\delta$ 与同一条轨迹，固定 $\tau$。如果把有效噪声上界从 $\delta$ 改用更大的 $\eta$，比较两次停止步，说明从定理给出的界中能推出什么、又不能推出真实误差必然朝哪个方向变化。

</div>
