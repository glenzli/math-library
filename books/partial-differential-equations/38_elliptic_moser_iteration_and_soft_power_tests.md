# 第三十八章　系数不光滑，怎样把局部平均推成最大值控制

一份椭圆方程的系数可以在材料界面上突然改变，因而不能一上来就对解连续地求高阶导数。我们还能问一个较基础的问题：若已知一个球中的平方平均不大，靠近球心是否也不会有很高的尖峰？用的工具是弱方程与 Sobolev 不等式。每一次只把积分幂提高一档，同时付出一点半径；如果各档成本相乘仍然有限，就能走完无限多档，最后控制本质上确界。

## 38.1 弱方程里不要直接塞入一个无法控制的幂

在 $\Omega\subset\mathbb R^n$（$n\ge3$）上，实矩阵 $A(x)$ 可测，满足
$$
 A(x)\xi\cdot\xi\ge\lambda|\xi|^2,\qquad
 |A(x)\xi|\le\Lambda|\xi|,\qquad 0<\lambda\le\Lambda.
$$
设 $u\in H^1_{\rm loc}(\Omega)$ 非负，且为 $-\operatorname{div}(A\nabla u)\le0$ 的弱次解，即 $\int A\nabla u\cdot\nabla\varphi\le0$ 对非负紧支撑光滑 $\varphi$ 成立。矩阵不必对称，也无须有偏导数。

对 $m\ge2$ 及截断高度 $M>0$，在 $s\ge0$ 上设
$$
 \vartheta_M(s)=\frac{sM}{s+M},\qquad
 \Phi_M(s)=s\vartheta_M(s)^{m-2},\qquad
 W_M(s)=s\vartheta_M(s)^{(m-2)/2}.
$$
$m=2$ 时定义 $\Phi_M=W_M=s$，避免在零处解释零次幂。固定 $M$ 时它们的导数有界，且当 $M\uparrow\infty$ 时 $W_M(s)\uparrow s^{m/2}$。对 $s>0$，令 $a=(m-2)M/(s+M)$，则
$$
 \Phi_M'=\vartheta_M^{m-2}(1+a),\qquad
 (W_M')^2=\vartheta_M^{m-2}(1+a/2)^2,\qquad
 \frac{\Phi_M^2}{\Phi_M'}\le W_M^2,\qquad
 (W_M')^2\le\tfrac m2\Phi_M'.
 \tag{38.1}
$$
最后一界来自 $(1+a/2)^2\le(1+a)(1+a/2)$ 且 $a\le m-2$。零点处比例用连续极限理解，相乘的不等式仍成立。

**引理 38.1（截断的幂能量）。** 对任意非负 $\eta\in C_c^\infty(\Omega)$，
$$
 \int_\Omega |\nabla(\eta W_M(u))|^2
      \le C m\int_\Omega W_M(u)^2|\nabla\eta|^2,
 \tag{38.2}
$$
其中 $C$ 只依赖椭圆性常数。

**证明。** 用 $\eta^2\Phi_M(u)$ 作为非负检验。它在紧支撑 $H^1$ 中，因为 $\Phi_M$ 有界导数且在零处为零；对它作保非负的局部光滑化，可将弱不等式由光滑函数传过来。展开梯度，用椭圆性及 Young 不等式，
$$
 \lambda\int\eta^2\Phi_M'(u)|\nabla u|^2
 \le 2\Lambda\int\eta\,\Phi_M(u)|\nabla u|\,|\nabla\eta|
 \le \tfrac\lambda2\int\eta^2\Phi_M'(u)|\nabla u|^2+
         C\int W_M(u)^2|\nabla\eta|^2.
$$
这里用到 (38.1) 中的比例界。吸收第一项，再由 $\nabla W_M(u)=W_M'(u)\nabla u$ 和另一条 (38.1) 控制乘积梯度，得到 (38.2)。$\square$

固定有限 $M$ 时全部检验都合法；没有用到 $u^{m/2}$ 本来就在 $H^1$，更没有用到 $u$ 已经本质有界。

## 38.2 逐次换幂，总成本仍能收敛

记 $\chi=n/(n-2)$。取同心球 $B_r\subset B_R\Subset\Omega$，空间截断在 $B_r$ 等于一，梯度至多 $C/(R-r)$。用零延拓 Sobolev 不等式控制 $\eta W_M(u)$ 的 $L^{2\chi}$，由 (38.2) 并令 $M\uparrow\infty$，便有
$$
 \|u\|_{L^{m\chi}(B_r)}\le
 \left(\frac{C m}{(R-r)^2}\right)^{1/m}\|u\|_{L^m(B_R)}.
 \tag{38.3}
$$
这里假定右边有限；左边由单调收敛获得，正是这一档额外得到的可积性。

**定理 38.2（椭圆 Moser 局部上界）。** 在上述条件下，
$$
 \operatorname*{ess\,sup}_{B_r}u
 \le C (R-r)^{-n/2}\|u\|_{L^2(B_R)}
 \qquad(0<r<R).
 \tag{38.4}
$$

**证明。** 令 $m_j=2\chi^j$、$r_j=r+(R-r)2^{-j}$，将 (38.3) 应用于 $r_{j+1}<r_j$。$r_j-r_{j+1}=(R-r)2^{-j-1}$。依次相乘，因
$$
 \sum_{j\ge0}\frac1{m_j}=\frac n4,\qquad
 \sum_{j\ge0}\frac{1+j}{m_j}<\infty,
$$
常数因子及 $m_j$、$2^{j+1}$ 的相应幂有有限乘积，而 $(R-r)$ 的指数趋于 $-n/2$。最后把所有范数限制到固定的 $B_r$；在有限测度球内，若 $u$ 的 $L^{m_j}$ 范数一致受控而 $m_j\to\infty$，则超过该上界的正测度集不可能存在。取极限得到 (38.4)。$\square$

令 $r=R/2$，式 (38.4) 写成常数乘平方平均的平方根。对任何 $0<q<2$，也有 $\operatorname*{ess\,sup}_{B_{R/2}}u\le C_q R^{-n/q}\|u\|_{L^q(B_R)}$。为见此，记 $M(s)=\operatorname*{ess\,sup}_{B_s}u$、$D=\|u\|_{L^q(B_R)}$。当 $R/2\le r<s\le3R/4$ 时，(38.4) 和分解 $u^2=u^{2-q}u^q$ 给
$$
 M(r)\le C (s-r)^{-n/2} M(s)^{1-q/2}D^{q/2}.
$$
对任给 $\theta\in(0,1)$，加权 Young 不等式将右边界为 $\theta M(s)+C_{q,\theta}(s-r)^{-n/q}D$。以间距 $R2^{-j-3}$ 从 $R/2$ 迭代趋向 $3R/4$，选 $\theta<2^{-n/q}$，右边形成收敛等比和；尾项因 $M(3R/4)<\infty$ 而消失，得到所述界。这个步骤是在已经由 $L^2$ 获得局部有限性之后，不是假设未知的上界存在。

这里仅建立上界，还没有推出正解的 Harnack 比较或连续性。迭代方法的早期来源可见 [Moser 的椭圆正则性论文](https://doi.org/10.1002/cpa.3160130308)。

## 习题

<div data-mb-exercise="ch38-ex01">

**38.1　最初一档的检验。** 在 $m=2$ 直接展开 $\eta^2u$ 的弱检验，给出 $\int\eta^2|\nabla u|^2\le C\int u^2|\nabla\eta|^2$。指出哪里只用椭圆性，哪里使用了系数上界。

</div>

<div data-mb-exercise="ch38-ex02">

**38.2　截断的高值部分。** 对固定 $M$ 和 $m>2$，比较 $s\gg M$ 时 $\Phi_M(s),W_M(s)$ 与 $s^{m-1},s^{m/2}$ 的增长；用 (38.1) 说明为什么 $\Phi_M(u)$ 可作为 $H^1$ 检验的因子。

</div>

<div data-mb-exercise="ch38-ex03">

**38.3　核对乘积指数。** 对 $m_j=2\chi^j$，计算 $\sum 1/m_j$ 和 $\sum j/m_j$，并说明在 (38.3) 中每档若把 $m$ 换成 $m^2$，半径指数是否会变化。

</div>

<div data-mb-exercise="ch38-ex04">

**38.4　横跨跳变材料也可以有有界弱解。** 令 $A=a(x_1)I$，其中 $a=a_+>0$ 于 $x_1>0$、$a=a_->0$ 于 $x_1<0$。在一个以零为中心的球中，构造连续、分段仿射、非负的解，使法向梯度在界面跳变但通量不跳。

</div>

<div data-mb-exercise="ch38-ex05">

**38.5　球平均里的尺度。** 对 $v(z)=u(x_0+Rz)$ 写出系数和 $L^2$ 范数的变换，并从单位球的 (38.4) 恢复半径 $R$ 时的因子。用常数解说明对所有半径都统一的估计不能任意改变这个幂。

</div>

[本章习题解答](SOLUTIONS.md#第三十八章)
