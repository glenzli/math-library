# 第一百五十八章　Beta 半径的统一中等偏差：从密度展开到相对尾概率

第 157 章证明截断 Haar 矩阵的模平方多重集等于独立的 Beta$(k,M)$ 变量，并获得最外根的大尺度极限。若要看最外根的精细波动，仅用普通中心极限定理并不够：最大值落在高斯标准差之外增长的阈值，那里单点尾概率趋于零。我们需要一种误差相对于尾概率本身趋零的近似，而且要对许多不同 Beta 形状参数同时有效。本章在两个形状参数都与 $n$ 同阶的区间内证明这样的统一估计。

## 158.1　归一化密度在对数尺度窗口中的展开

固定 $0<c<C<\infty$。令 $B\sim\operatorname{Beta}(a,b)$，允许正实形状参数 $a,b$ 随 $n$ 改变，但始终满足 $cn\le a,b\le Cn$。记
$$
S=a+b,\quad \mu=a/S,\quad \sigma^2=\frac{\mu(1-\mu)}{S+1},\quad Z=\frac{B-\mu}{\sigma}.
$$
因此 $\mu$ 和 $1-\mu$ 都有与 $n$ 无关的正下界，$\sigma$ 与 $n^{-1/2}$ 同阶。定义标准正态密度 $\phi(t)=(2\pi)^{-1/2}e^{-t^2/2}$、右尾 $\bar\Phi(t)=\int_t^\infty\phi(u)du$。

**定理 158.1（Beta 标准化密度的相对统一近似）。** 对每个固定 $L>0$，当 $n\to\infty$，在全部合法参数 $a,b$ 及 $|t|\le L\log n$ 上，$Z$ 的密度 $f_Z$ 满足
$$
\log f_Z(t)=\log\phi(t)+O_{c,C,L}\left(\frac{1+|t|^3}{\sqrt n}\right).
\tag{158.1}
$$
此外该窗口中有导数估计
$$
(\log f_Z)'(t)=-t+O_{c,C,L}\left(\frac{1+t^2}{\sqrt n}\right).
\tag{158.2}
$$

**证明。** Beta$(a,b)$ 的密度为 $x^{a-1}(1-x)^{b-1}/B(a,b)$。标准化坐标的密度 $f_Z(t)=\sigma f_B(\mu+\sigma t)$，在区间 $|t|\le L\log n$ 中，$\mu+\sigma t$ 始终远离 0 和 1（充分大 $n$ 后）。Stirling 公式在 $a,b,S$ 均与 $n$ 同阶时给
$$
B(a,b)=\sqrt{2\pi/S}\,\mu^{a-1/2}(1-\mu)^{b-1/2}(1+O(n^{-1})).
$$
所以 $f_Z(0)=(2\pi)^{-1/2}\sqrt{S/(S+1)}(1+O(n^{-1}))$。取对数得 $\log f_Z(0)=\log\phi(0)+O(n^{-1})$。

令 $g(x)=(a-1)\log x+(b-1)\log(1-x)$，则
$$
g'(\mu)=-1/\mu+1/(1-\mu)=O(1),
\qquad g''(\mu)=-\frac{S}{\mu(1-\mu)}+O(1).
$$
在上述整个窗口中，$|g'''(x)|\le C' n$，因为 $a,b=O(n)$ 而 $x,1-x$ 有正下界。因此 $g(\mu+\sigma t)-g(\mu)$ 的 Taylor 展开为 $O(|t|/\sqrt n)-\frac12t^2+O(t^2/n)+O(|t|^3/\sqrt n)$（利用 $\sigma^2g''(\mu)=-1+O(1/n)$）。连同零点值即得 (158.1)。同理对 $g'$ 展开并乘 $\sigma$，给 (158.2)。各界均统一于合法的参数区间。证毕。

这一证明不仅保证对固定的标准化位置收敛为高斯密度，而且在增长至 $L\log n$ 的窗口中相对密度误差都趋零，因为 $(\log n)^3/\sqrt n\to0$。下一步需把密度估计变成尾积分估计，并保证窗口外部分相对于所求尾概率仍可忽略。

## 158.2　正态尾概率与对数凹远端控制

**引理 158.2（Gaussian Mills 界）。** 对 $u>0$，
$$
\frac{u}{1+u^2}\phi(u)\le\bar\Phi(u)\le\frac{\phi(u)}u.
\tag{158.3}
$$
特别地 $\bar\Phi(u)\sim\phi(u)/u$ 当 $u\to\infty$。

**证明。** 由 $\phi'(t)=-t\phi(t)$，对 $t\ge u$ 有 $\bar\Phi(u)\le\int_u^\infty(t/u)\phi(t)dt=\phi(u)/u$。分部积分给
$$
\bar\Phi(u)=\frac{\phi(u)}u-\int_u^\infty\frac{\phi(t)}{t^2}dt
\ge\frac{\phi(u)}u-\frac{\bar\Phi(u)}{u^2},
$$
化简得到下界。两界相除的比例趋一，得极限。证毕。

**定理 158.3（统一相对右尾估计）。** 在定理 158.1 的参数范围内，对每个固定 $L>0$，
$$
\sup_{\substack{cn\le a,b\le Cn\\0\le t\le L\log n}}
\left|\frac{\Pr(Z>t)}{\bar\Phi(t)}-1\right|\longrightarrow0.
\tag{158.4}
$$

**证明。** 选固定 $D>L$，令 $T_n=D\log n$。充分大 $n$ 时，$T_n$ 在 $Z$ 的支持内部。由 (158.1)，在 $0\le u\le T_n$ 有 $f_Z(u)=\phi(u)(1+o(1))$（统一误差与参数无关）。因此对 $0\le t\le L\log n$，
$$
\int_t^{T_n}f_Z(u)du=(1+o(1))\big[\bar\Phi(t)-\bar\Phi(T_n)\big].
$$
还需控制 $u>T_n$。对充分大 $n$，$a,b>1$，所以原 Beta 密度的对数严格凹；仿射标准化保持对数凹性。由 (158.2)，$(\log f_Z)'(T_n)\le -T_n/2$。因此在支持中所有 $u\ge T_n$，切线不等式给 $f_Z(u)\le f_Z(T_n)e^{-(u-T_n)T_n/2}$；支持以外密度为零，也满足此上界。积分得
$$
\Pr(Z>T_n)\le\frac{2 f_Z(T_n)}{T_n}=O(\phi(T_n)/T_n).
$$
由 (158.3)，这一上界以及 $\bar\Phi(T_n)$ 相比于 $\bar\Phi(L\log n)$ 均可忽略，因为两阈值差的平方项使比值中有 $\exp[-(D^2-L^2)(\log n)^2/2]$ 的因子。对所有 $t\le L\log n$，其尾概率比的分母至少为 $\bar\Phi(L\log n)$，故远端积分及截断的 Gaussian 尾都相对可忽略。代回上述统一近似即得 (158.4)。证毕。

需要强调，普通 CLT 的绝对误差趋零不能建立这种相对误差估计；例如当 $\bar\Phi(t)$ 已经按 $n^{-1}$ 缩小时，绝对误差 $o(1)$ 仍可能比目标概率更大。本章用局部密度的统一相对界和远端两重控制，才真正适用于这样的增长阈值。

## 158.3　尾概率对微小阈值移动的敏感性

**推论 158.4（微小位置误差的统一稳定性）。** 若 $t_n\ge1$、$t_n\le L\log n$，且 $\varepsilon_n$ 满足 $(1+t_n)|\varepsilon_n|\to0$，则
$$
\frac{\bar\Phi(t_n+\varepsilon_n)}{\bar\Phi(t_n)}\to1.
\tag{158.5}
$$
若 $t_n,\varepsilon_n$ 随额外参数变化、并且上述控制统一，则结论也统一。进一步，在 Beta 参数范围内用 (158.4)，标准化阈值的这一误差不会影响尾概率的相对主项。

**证明。** 对 $t>0$，$-(\log\bar\Phi)'(t)=\phi(t)/\bar\Phi(t)\le t+t^{-1}$，来自 (158.3)。在 $t_n$ 与 $t_n+\varepsilon_n$ 之间，当 $n$ 足够大，两者至少为 $1/2$，因此 $|\log\bar\Phi(t_n+\varepsilon_n)-\log\bar\Phi(t_n)|\le C(1+t_n)|\varepsilon_n|\to0$。取指数得 (158.5)，统一版本同理。结合 (158.4) 即得最后的陈述。证毕。

## 习题

[查看本章题解](SOLUTIONS.md#第一百五十八章)

<div data-mb-exercise="ch158-ex01">

**习题 158.1。** 对 $a=b=n$ 的 Beta 变量，求 $\mu,\sigma$，并直接验证定理 158.1 中 $g'(\mu)=0$、$\sigma^2g''(\mu)=-1+O(n^{-1})$。

</div>

<div data-mb-exercise="ch158-ex02">

**习题 158.2。** 利用 (158.3)，求 $\bar\Phi(\sqrt{\log n})$ 的首阶，并说明误差为 $o(1)$ 的普通中心极限定理为什么不足以计算这个尾概率。

</div>

<div data-mb-exercise="ch158-ex03">

**习题 158.3。** 在合法 Beta 参数范围内，证明 $t=(\log n)^2$ 并不满足本章所证明的 (158.4) 阈值条件。说明该阈值是否超出本章定理直接给出的范围，并检查将证明中的积分截断改成 $D(\log n)^2$ 后相对估计是否仍能建立。

</div>

<div data-mb-exercise="ch158-ex04">

**习题 158.4。** 设 $t_n=C_0\log n$ 且 $\varepsilon_n=O((\log n)^2/\sqrt n)$，其中 $C_0>0$ 固定。核对 (158.5) 的误差条件，并给出相应 Beta 尾部的统一相对近似。

</div>

<div data-mb-exercise="ch158-ex05">

**习题 158.5。** 从定理 158.3 及 Mills 上界证明，对任何固定合法参数区间和 $c_0>0$，$n^p\Pr(Z>c_0\log n)\to0$ 对任意固定非负整数 $p$ 一致成立。

</div>
