# 第十二章　从极短时间的平均读出扩散生成元

知道了一条随机微分方程，仍不容易直接算出明天的温度读数。比较可行的办法是先选一个测量函数，问设备刚运行一小会儿后，它的平均读数变了多少。对线性测量，噪声的平均为零；换成弯曲的测量，向上和向下的扰动却不再互相抵消，二阶导数开始起作用。本章把小时间的平均变化写成一个算子，再解释为什么它能连到任意长时间的预测。目标不是让概率计算消失，而是把难算的整条路径先缩成一条可核对的局部规则。

## 12.1 先平均一步，再平均一步

取[第九章](09_lipschitz_stochastic_differential_equations.md)的实值强解
$$
dX_t^x=b(X_t^x)\,dt+\sigma(X_t^x)\,dB_t,\qquad X_0^x=x.
$$
本章假设 $b,\sigma$ 全局 Lipschitz 且有界。记 $\mathcal B$ 为所有有界一致连续函数的空间，范数为 $\|f\|_\infty$。令
$$
P_t f(x)=\mathbb E[f(X_t^x)].
$$

**命题 12.1（转移半群）。** $P_0f=f$，$P_{s+t}f=P_sP_t f$，且 $P_t$ 保持非负性、常数、$\mathcal B$，并满足 $\|P_tf\|_\infty\le\|f\|_\infty$。对每个 $f\in\mathcal B$，$\|P_tf-f\|_\infty\to0$ 当 $t\downarrow0$。

**证明。** 非负性、常数和范数界直接由期望得出。同一布朗运动下耦合两个初值，推论 9.2 给出 $\mathbb E|X_t^x-X_t^y|^2\le C_t|x-y|^2$。对任意 $\delta>0$，在两终点相差不超过 $\delta$ 的事件上，用 $f$ 的一致连续模 $\omega_f(\delta)$ 控制差；在其余事件上，用 $2\|f\|_\infty$ 乘以 $C_t|x-y|^2/\delta^2$，故 $P_t f$ 一致连续。

固定 $s$，把过程从 $X_s^x$ 重新启动，使用独立于 $\mathcal F_s$ 的增量 $B_{s+r}-B_s$。对有限值的 $\mathcal F_s$ 可测初值，每个可能起点的 Picard 迭代只看该新布朗路径；在对应初值事件上取条件期望，即得到 $P_t f$ 作用于这个起点。用有限值变量在 $L^2$ 中逼近 $X_s^x$，推论 9.2 让重启解收敛，$f$ 与 $P_tf$ 有界一致连续，使上述条件期望等式在 $L^1$ 中传到极限。移位后的原解符合该重启方程，由路径唯一性相合，所以 $\mathbb E[f(X^x_{s+t})\mid\mathcal F_s]=P_t f(X_s^x)$。再取期望即得半群律。

最后，由等距与漂移的有界性，
$$
\sup_x\mathbb E|X_t^x-x|^2\le 2\|b\|_\infty^2t^2+2\|\sigma\|_\infty^2t.
$$
对 $f(X_t^x)-f(x)$ 按偏移是否超过 $\delta$ 作同样分割，先令 $t\downarrow0$ 再令 $\delta\downarrow0$，得到一致范数收敛。 $\square$

## 12.2 二阶项出现在平均变化里

对 $f\in\mathcal B$，若 $(P_tf-f)/t$ 当 $t\downarrow0$ 在 $\mathcal B$ 的一致范数中有极限，就称 $f$ 属于**生成元定义域**，并记该极限为 $Gf$。我们不需要先刻画这个完整定义域；多项常见读数只要检查两阶导数即可。

**定理 12.2（平滑读数的生成元和短时平均公式）。** 若 $f$ 二阶连续可微，且 $f,f',f''$ 均有界一致连续，则
$$
Gf=\mathcal Lf,\qquad
\mathcal L f=b f'+\tfrac12\sigma^2f'',
\tag{12.1}
$$
并且对每个 $x$，
$$
M_t=f(X_t^x)-f(x)-\int_0^t\mathcal L f(X_s^x)\,ds
\tag{12.2}
$$
是在每个有限时域平方可积的鞅。因此
$$
P_t f-f=\int_0^t P_s\mathcal L f\,ds,\qquad
\frac{d}{dt}P_t f=P_t\mathcal L f.
\tag{12.3}
$$
第一个等式可逐点理解，第二个导数在一致范数中成立，$t=0$ 时为右导数。

**证明。** 用[伊藤公式](07_ito_formula_for_continuous_ito_processes.md)得式（12.2）等于 $\int_0^t f'(X_s^x)\sigma(X_s^x)\,dB_s$。被积函数连续适应且有界，所以这是真正的平方可积鞅。取期望并交换时间积分得到式（12.3）的第一个等式。$\mathcal L f$ 有界一致连续：各因子具有该性质，且乘积保持。由命题 12.1，$\|P_s\mathcal L f-\mathcal L f\|_\infty\to0$ 当 $s\downarrow0$。把第一个等式除以 $t$，积分平均即收敛到 $\mathcal Lf$，证明式（12.1）。利用半群和收缩界，$s\mapsto P_s\mathcal L f$ 在每个 $s\ge0$ 一致范数连续：向右用 $P_s(P_hg-g)$，向左用 $P_{s-h}(P_hg-g)$。对式（12.3）的时间积分作差商，得到第二个等式。 $\square$

式（12.3）给出 $P_t\mathcal L f$，并没有靠这一证明断定 $x\mapsto P_t f(x)$ 二阶可微。若只需要抽象生成元，半群律已给 $G(P_t f)=P_t Gf$：把 $(P_h-I)P_tf/h$ 化为 $P_t(P_h-I)f/h$ 再取极限。不应将这个等式混同为对任意初始函数已得到经典偏微分方程解。

## 12.3 两个短时尺度

标准布朗运动对 $f(x)=\cos(kx)$ 满足 $P_tf(x)=e^{-k^2t/2}\cos(kx)$，所以生成元给出 $-\frac{k^2}{2}\cos(kx)$。另一方面，若 $f(x)=\min(|x|,1)$，从 $x=0$ 看短时间的平均，其增长量约为 $\sqrt{2t/\pi}$ 而不是 $t$ 的一阶倍数。即使 $f$ 有界一致连续，也不一定进入生成元定义域。若只想求停止前的某个平均，常可换一个二阶可微的辅助函数，而不直接使用不光滑的原读数。

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 取 $X_t^x=x+ct+\eta B_t$，$f(x)=\sin(kx)$，$c,\eta,k\in\mathbb R$。用正态特征函数求 $P_t f$，并用其右导数核对式（12.1）。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 对 $X_t=B_t$，证明 $e^{k^2t/2}\cos(kB_t)$ 是每个有限时域上的鞅。分别用条件正态增量和伊藤公式推导，指出前者用了什么时间结构。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 对 $f(x)=\min(|x|,1)$，严格证明 $P_t f(0)/\sqrt t\to\sqrt{2/\pi}$，因此 $f$ 不在布朗半群于 $\mathcal B$ 上的生成元定义域中。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 确定运动 $X_t^x=x+t$ 仍有 $P_t f(x)=f(x+t)$。证明若把函数空间放宽为所有有界连续函数，一致范数的强连续性可能失败。试取 $f(x)=\sin(x^2)$，寻找相距渐近为零、函数值却分别为 $1,-1$ 的点。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 标准布朗运动从 $x\in(-a,b)$ 出发，$a,b>0$，首次出区间时刻为 $\tau$。取辅助函数 $u(x)=(x+a)(b-x)$，对 $t\wedge\tau$ 用伊藤公式，先证明 $\mathbb E_x\tau<\infty$，再求 $\mathbb E_x\tau$。不要预先假设退出几乎必然发生。

</div>
