# 第三十一章　累计增长已经确定，怎样再恢复密度和单项系数的渐近

上一章证明在非负测度情形，Laplace 变换的纯幂律渐近能够反推出累计质量的主幂律。然而累计质量相当于把局部振荡积分了一遍，已知累计函数的渐近并不意味着它的导数具有对应渐近。若额外知道密度最终单调，就可以用前后两个有限区间的平均夹住该点的密度，利用累计幂律恢复逐点增长。离散生成函数也有完全对应的结论：从接近单位圆上一的径向奇性读出系数部分和，再在单调条件下恢复单项。本章证明这两种转化，并构造非负但振荡的反例，明确每一步所需条件。

## 31.1 单调密度定理

设 $f:[0,\infty)\to[0,\infty)$ 局部可积，累计函数 $U(t)=\int_0^t f(x)\,dx$。允许 $f$ 在前面有限区间内任意变化。

**定理 31.1（纯幂律单调密度定理）。** 假设 $U(t)\sim D t^\alpha$，其中 $D,\alpha>0$，且 $f$ 从某个有限位置起单调非减或单调非增（取单调代表元）。则
$$
 f(t)\sim D\alpha t^{\alpha-1}\qquad(t\to\infty).
 \tag{31.1}
$$

**证明。** 首先假设 $f$ 最终非减。取固定 $0<\lambda<1<\Lambda$。对于充分大的 $t$，各区间均位于最终单调部分，由
$$
 \int_{\lambda t}^t f(x)dx\le(1-\lambda)t f(t),\qquad
 \int_t^{\Lambda t} f(x)dx\ge(\Lambda-1)t f(t),
$$
得
$$
 \frac{U(t)-U(\lambda t)}{(1-\lambda)t}
 \le f(t)\le
 \frac{U(\Lambda t)-U(t)}{(\Lambda-1)t}.
$$
两侧除以 $t^{\alpha-1}$，利用累计幂律得
$$
 D\frac{1-\lambda^\alpha}{1-\lambda}
 \le\liminf_{t\to\infty}\frac{f(t)}{t^{\alpha-1}}
 \le\limsup_{t\to\infty}\frac{f(t)}{t^{\alpha-1}}
 \le D\frac{\Lambda^\alpha-1}{\Lambda-1}.
$$
先令 $t\to\infty$、再让 $\lambda\uparrow1,\Lambda\downarrow1$，两端均趋于 $D\alpha$。若 $f$ 最终非增，前后两个平均的上下界恰好颠倒，因而分别用后段平均作下界、前段平均作上界；它们在两个比值趋于一时仍同样收敛到 $D\alpha$。证毕。

这不是将 $U(t)\sim Dt^\alpha$ 形式化求导，而是由单调性建立差商夹逼。固定倍数区间的平均已经足够，因为幂函数在一处可微，之后可以让倍数趋于一。若没有对密度的局部变化作额外控制，形式求导可能得到错误结论。

## 31.2 Laplace 变换的密度级 Tauber 推论

**推论 31.2（Laplace 渐近恢复最终单调密度）。** 设非负局部可积函数 $f$ 的 Laplace 变换
$$
 L(s)=\int_0^\infty e^{-sx}f(x)\,dx
$$
对所有 $s>0$ 有限，且 $L(s)\sim C s^{-\alpha}$（$C,\alpha>0$）。若 $f$ 最终单调，则
$$
 f(x)\sim\frac{C}{\Gamma(\alpha)}x^{\alpha-1}.
$$

**证明。** 上一章的正测度 Tauber 定理应用于 $d\mu=f\,dx$，给累计渐近 $U(t)\sim C t^\alpha/\Gamma(\alpha+1)$。由定理 31.1，$f(t)\sim C\alpha t^{\alpha-1}/\Gamma(\alpha+1)$，利用 Gamma 递推即得。证毕。

若 $\alpha=1$，结论简化为 $f(x)\to C$，此时小参数的信息是 $sL(s)\to C$。对于非单调输入，该极限一般只反映某种累计平均，而不迫使每个时刻的函数值收敛。

## 31.3 非负振荡反例

**例 31.3（累计幂律并不推出导数幂律）。** 固定 $\alpha>0$，取 $f(x)=x^{\alpha-1}(1+\varepsilon\sin x)$ 在 $x\ge1$ 上，其中 $0<\varepsilon<1$，在 $[0,1)$ 内取零。它非负且局部可积。分离累计积分，
$$
 U(t)=\frac{t^\alpha-1}{\alpha}+\varepsilon\int_1^t x^{\alpha-1}\sin x\,dx .
$$
对振荡项分部积分得到
$$
 \int_1^t x^{\alpha-1}\sin x\,dx
 =[-x^{\alpha-1}\cos x]_1^t
 +(\alpha-1)\int_1^t x^{\alpha-2}\cos x\,dx.
$$
若 $\alpha>1$，绝对值至多为 $O(1+t^{\alpha-1})$；若 $0<\alpha<1$，剩余积分绝对可积、端点项有界，故为 $O(1)$；若 $\alpha=1$，只剩有界端点项。三种情形均为 $o(t^\alpha)$，所以 $U(t)\sim t^\alpha/\alpha$。由上一章 Abel 定理，$L(s)\sim\Gamma(\alpha)s^{-\alpha}$。然而 $f(x)/x^{\alpha-1}=1+\varepsilon\sin x$ 没有极限。

这一例子满足整个正测度 Tauber 结论，却不满足密度级结论。它没有违反单调密度定理，因为所采用的额外单调性恰被振荡破坏。尤其在 $\alpha=1$ 时，即使变换精确具有 $1/s$ 的主奇性，输入也不必趋于一个常数。

## 31.4 生成函数与离散 Tauber 恢复

设 $(a_k)_{k\ge0}$ 为非负数列，并假设生成函数
$$
 A(r)=\sum_{k=0}^\infty a_k r^k
$$
对 $0<r<1$ 收敛。

**定理 31.4（生成函数纯幂律的部分和定理）。** 对 $C,\alpha>0$，
$$
 A(r)\sim C(1-r)^{-\alpha}\quad(r\uparrow1)
 \quad\Longleftrightarrow\quad
 \sum_{k=0}^n a_k\sim\frac C{\Gamma(\alpha+1)}n^\alpha
 \quad(n\to\infty).
 \tag{31.2}
$$
若数列额外满足最终单调，则在 (31.2) 下
$$
 a_n\sim\frac C{\Gamma(\alpha)}n^{\alpha-1}.
 \tag{31.3}
$$

**证明。** 令离散正测度 $\mu=\sum_{k\ge0}a_k\delta_k$。其累计函数为 $U(t)=\sum_{k\le\lfloor t\rfloor}a_k$，由 $\lfloor t\rfloor/t\to1$，其幂律渐近与整数部分和渐近等价。Laplace–Stieltjes 变换为 $L(s)=\sum a_ke^{-sk}=A(e^{-s})$，且 $1-e^{-s}\sim s$ 当 $s\downarrow0$，所以生成函数渐近等价于 $L(s)\sim C s^{-\alpha}$。上一章两个方向的定理给出 (31.2)。

为证单项渐近，将数列视为非负阶梯密度 $f(t)=a_{\lfloor t\rfloor}$，则它最终单调。其累计积分在整数 $n$ 上恰为 $\sum_{k=0}^{n-1}a_k$，在其他位置由相邻两个整数累计积分单调夹逼；由 (31.2) 得它具有相同的 $C t^\alpha/\Gamma(\alpha+1)$ 增长。应用定理 31.1，再在整数点 $t=n$ 取值，得到 (31.3)。若担心跳点代表元，可以选择右连续的阶梯函数，它仍最终单调且在整数点正好为 $a_n$，夹逼证明不受跳跃影响。证毕。

例如对于 $a_n=n+1$，几何级数微分给 $A(r)=1/(1-r)^2$，故部分和 $\sum_{k=0}^n(k+1)\sim n^2/2$，单项渐近 $a_n\sim n$，与 (31.2)、(31.3) 均一致。

**例 31.5（离散单项反例）。** 令 $a_n$ 在偶数指标取二、在奇数指标取零，则
$$
 A(r)=2\sum_{j\ge0}r^{2j}=\frac2{1-r^2}\sim\frac1{1-r}.
$$
因此部分和的确渐近于 $n$，事实上它等于 $2(\lfloor n/2\rfloor+1)$。但单项系数不断在零和二之间跳跃，并不趋向一。这正是 (31.2) 成立而 (31.3) 不成立的实例。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1** 若最终单调的非负函数满足 $\int_0^t f(x)\,dx\sim5t^3$，求 $f(t)$ 的渐近，并说明哪种最终单调方向与该结果相容。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2** 若正的最终单调密度的 Laplace 变换满足 $L(s)\sim2s^{-1/2}$，求密度的渐近常数与次数（可用 $\Gamma(1/2)=\sqrt\pi$）。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3** 对 $f(x)=1+\frac12\cos x$，$x\ge0$，直接计算累计积分与 Laplace 变换，验证它满足 $sL(s)\to1$ 但密度不收敛。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4** 若某非负数列的生成函数满足 $A(r)\sim6(1-r)^{-3}$，求部分和的渐近。若已知数列最终单调，再求单项的渐近。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5** 取 $a_n=(n+1)(1+(-1)^n)$。求生成函数、其主奇性与部分和的渐近，并说明为什么不能恢复单项为某个固定倍数的 $n$。

</div>

[本章习题解答](SOLUTIONS.md#第三十一章)
