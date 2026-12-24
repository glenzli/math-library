# 第三十二章　Mittag–Leffler 松弛为什么是正指数函数的混合

第九章解出了分数阶松弛方程：对 $0<\alpha<1$，解不是一个普通指数函数，而是 Mittag–Leffler 级数。级数虽然有明确系数，但在较大的正时间上，大量正负项之间会发生抵消，也不容易直接读出解是否一直为正、是否递减以及到底以多快的速度趋于零。这里把解析表达式的分支切线变成一份非负密度，随后用实变量积分重建整个解。这样不仅能够逐阶判断导数的符号，还可以准确计算长时间尾项的常数。

## 32.1 从分数次幂到 Stieltjes 密度

固定 $0<\alpha<1$、$\lambda>0$，使用主值复对数，令
$$
 F(z)=\frac{z^{\alpha-1}}{z^\alpha+\lambda},
 \qquad z\in\mathbb C\setminus(-\infty,0].
$$
在这个割平面上，$\arg(z^\alpha)$ 属于 $(-\alpha\pi,\alpha\pi)$，所以 $z^\alpha$ 不可能等于负实数 $-\lambda$，函数全纯。

**定理 32.1（Stieltjes 表示）**　对 $s>0$，
$$
 F(s)=\int_0^\infty\frac{\rho_{\alpha,\lambda}(r)}{s+r}\,dr,
$$
其中
$$
 \rho_{\alpha,\lambda}(r)
 =\frac{\lambda\sin(\pi\alpha)}{\pi}
  \frac{r^{\alpha-1}}
  {r^{2\alpha}+2\lambda r^\alpha\cos(\pi\alpha)+\lambda^2},
 \qquad r>0 .
$$
这是一份严格正的概率密度，即 $\int_0^\infty\rho_{\alpha,\lambda}(r)\,dr=1$。

**证明。** 在负实轴上方趋近 $-r$ 时，有
$$
 F(-r+i0)=
 -\frac{r^{\alpha-1}e^{i\pi\alpha}}{\lambda+r^\alpha e^{i\pi\alpha}},
$$
其虚部为负，且 $-\pi^{-1}\operatorname{Im} F(-r+i0)$ 正好是所给密度。下方边界值是其共轭。

围绕负实轴割线取钥匙孔围道，对 $F(z)/(z-s)$ 用留数定理。外圆半径为 $R$，内圆半径为 $\varepsilon$；先令割线两侧的辐角趋于 $\pm\pi$。大 $|z|$ 时 $F(z)=O(1/|z|)$，小 $|z|$ 时 $F(z)=O(|z|^{\alpha-1})$，所以外圆贡献为 $O(R^{-1})$，内圆贡献为 $O(\varepsilon^\alpha)$。两侧线段方向相反，上侧从 $-R$ 向 $-\varepsilon$，下侧反向，两段贡献相加为
$$
 \int_\varepsilon^R
 \frac{F(-r-i0)-F(-r+i0)}{s+r}\,dr .
$$
除以 $2\pi i$ 后，令 $\varepsilon\downarrow0$、$R\uparrow\infty$，由所得留数等于 $F(s)$ 即得表示式。

因 $0<\alpha<1$，$\sin(\pi\alpha)>0$，而分母是 $|\lambda+r^\alpha e^{i\pi\alpha}|^2>0$，所以密度严格正。它在零点的数量级为 $r^{\alpha-1}$，在无穷远的数量级为 $r^{-\alpha-1}$，均可积。将表示式乘以 $s$ 并取 $s\to\infty$，由单调收敛定理，
$$
 \int_0^\infty\rho_{\alpha,\lambda}(r)\,dr
 =\lim_{s\to\infty}sF(s)
 =\lim_{s\to\infty}\frac{s^\alpha}{s^\alpha+\lambda}=1 .
$$
证毕。

密度在零点和无穷远的精确首项为
$$
 \rho_{\alpha,\lambda}(r)
 \sim \frac{\sin(\pi\alpha)}{\pi\lambda}r^{\alpha-1}
 \quad(r\downarrow0),\qquad
 \rho_{\alpha,\lambda}(r)
 \sim \frac{\lambda\sin(\pi\alpha)}{\pi}r^{-\alpha-1}
 \quad(r\to\infty).
$$
因此它不是集中在某个单一速率的原子，而是跨越全部正速率的分布。

## 32.2 正混合和完全单调性

定义第九章的分数松弛函数
$$
 U(t)=E_\alpha(-\lambda t^\alpha)
     =\sum_{j=0}^{\infty}
       \frac{(-\lambda)^jt^{\alpha j}}{\Gamma(1+\alpha j)}.
$$

**定理 32.2（正指数混合）**　对每个 $t\ge0$，
$$
 U(t)=\int_0^\infty e^{-rt}\rho_{\alpha,\lambda}(r)\,dr.
$$
特别地 $U(0)=1$，对于 $t>0$ 有 $0<U(t)<1$，且对任意整数 $n\ge0$，
$$
 (-1)^n U^{(n)}(t)=
 \int_0^\infty r^n e^{-rt}\rho_{\alpha,\lambda}(r)\,dr>0 .
$$

**证明。** 先取右侧定义为 $V(t)$，由密度的可积性和支配收敛，$V$ 有界并在 $[0,\infty)$ 连续。对实数 $s>0$，Tonelli 定理给出
$$
 \int_0^\infty e^{-st}V(t)\,dt
 =\int_0^\infty\frac{\rho_{\alpha,\lambda}(r)}{s+r}\,dr=F(s).
$$
另一方面，对 $s>\lambda^{1/\alpha}$，可对 $U$ 的级数作 Laplace 变换，因为绝对项积分之和为
$$
 \sum_{j=0}^\infty
 \frac{\lambda^j}{\Gamma(1+\alpha j)}
 \int_0^\infty e^{-st}t^{\alpha j}\,dt
 =\frac1s\sum_{j=0}^\infty(\lambda/s^\alpha)^j<\infty .
$$
交错系数求和给出 $s^{-1}/(1+\lambda/s^\alpha)=F(s)$。为核对唯一性，取 $s_0>\lambda^{1/\alpha}$，将有限符号测度 $e^{-s_0t}(U(t)-V(t))\,dt$ 用映射 $t\mapsto e^{-t}$ 推到 $[0,1]$。所得测度的每个非负整数次矩等于原变换差在 $s_0+n$ 的值，故全部为零。由第二十九章的紧支撑矩唯一性，推前测度为零；此映射在 $[0,\infty)$ 到 $(0,1]$ 间是 Borel 同胚，因此原符号测度也为零。连续性推出 $U=V$ 处处成立。严格不等式来自密度严格为正、总质量为一及 $e^{-rt}<1$ 对 $r,t>0$ 成立。任取一个正时间的紧邻域，其中 $r^n e^{-rt}$ 有统一的可积支配函数，可逐次对混合积分求导，得导数式。证毕。

一个光滑函数在正轴上若满足 $(-1)^n u^{(n)}\ge0$ 对所有非负整数成立，称它完全单调。因此上述松弛函数完全单调，并且每个交错符号事实上严格。这里先构造具体的正混合再证明性质，不需要反过来援引一般完全单调函数的表示定理。

## 32.3 精确长时间渐近和半阶例子

**定理 32.3（全部导数的首项）**　对每个固定整数 $n\ge0$，
$$
 \lim_{t\to\infty} t^{\alpha+n}(-1)^n U^{(n)}(t)
 =\frac{\sin(\pi\alpha)}{\pi\lambda}\Gamma(\alpha+n).
$$

**证明。** 对定理 32.2 的导数表示换元 $r=v/t$，得
$$
 t^{\alpha+n}(-1)^n U^{(n)}(t)
 =\int_0^\infty e^{-v}v^n\,t^{\alpha-1}
   \rho_{\alpha,\lambda}(v/t)\,dv .
$$
零点的密度渐近给出被积函数在每个 $v>0$ 的极限。为了得到可积支配，注意对非负 $q$，
$$
 |\lambda+q e^{i\pi\alpha}|
 \ge\cos(\pi\alpha/2)(\lambda+q).
$$
这是乘以 $e^{-i\pi\alpha/2}$ 后取实部得到的。因此 $\rho_{\alpha,\lambda}(r)\le C_{\alpha,\lambda}r^{\alpha-1}$ 对所有 $r>0$ 成立。换元后的被积函数受常数倍 $e^{-v}v^{\alpha+n-1}$ 支配。由支配收敛定理，极限即所给 Gamma 积分。证毕。

特别地 $U(t)\sim(\sin(\pi\alpha)\Gamma(\alpha)/(\pi\lambda))t^{-\alpha}$。由 Gamma 反射等式，也可以将首项常数写成 $1/(\lambda\Gamma(1-\alpha))$。这与普通指数衰减有明显差别。

当 $\alpha=1/2$，密度特别简洁：
$$
 \rho_{1/2,\lambda}(r)
 =\frac{\lambda}{\pi\sqrt r(r+\lambda^2)}.
$$
用 $1/(r+\lambda^2)=\int_0^\infty e^{-(r+\lambda^2)v}\,dv$ 和 Gamma 半阶积分换序，
$$
 U(t)=\frac{\lambda}{\sqrt\pi}
 \int_0^\infty\frac{e^{-\lambda^2v}}{\sqrt{t+v}}\,dv
 =e^{\lambda^2t}\operatorname{erfc}(\lambda\sqrt t),
$$
其中 $\operatorname{erfc}(a)=2\pi^{-1/2}\int_a^\infty e^{-x^2}\,dx$；最后代换 $x=\lambda\sqrt{t+v}$。这提供了级数之外的一个独立实积分表达式。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1** 对 $\alpha=1/2$，直接验证 $\rho_{1/2,\lambda}$ 的总质量为一，不使用 Stieltjes 表示。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2** 证明 $\rho_{\alpha,\lambda}$ 的 $p$ 次矩 $\int_0^\infty r^p\rho_{\alpha,\lambda}(r)\,dr$ 有限当且仅当 $-\alpha<p<\alpha$，其中 $p$ 为实数。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3** 用混合表示证明 $U$ 严格凸，且满足 $U(t+s)\ge U(t)U(s)$，其中 $t,s>0$。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4** 对 $\alpha=1/2,\lambda=2$，求 $U(t)$ 与 $-U'(t)$ 的长时间首项常数。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5** 证明 $U$ 满足 $t\mapsto-\frac{U'(t)}{U(t)}$ 在正轴上严格递减。提示：对指数加权后的概率密度计算方差。

</div>

[本章习题解答](SOLUTIONS.md#第三十二章)
