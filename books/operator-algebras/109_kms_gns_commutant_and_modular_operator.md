# 第一百零九章　KMS 态怎样把左乘、右乘与模算子联系起来

从一个一般的态构造 GNS 表示时，某些非零观测量可能作用在循环向量上得到零，右侧乘上另一个观测量之后却重新出现。因而在 GNS 空间里定义右乘，并不是只要写出一个公式就有意义。热平衡提供了恰当的控制：通过半个虚时间的平移和取星，可以得到一个反线性的等距变换，然后将有界左乘转化为右乘。由此可证明循环向量同时具有分离性，并算出闭 Tomita 算子的极分解中的正算子。这里直接从 KMS 关系推导，不预设模自同构群，也没有将目标等式作为热平衡的额外假设。

## 109.1　零长度理想与忠实商

设 $A$ 为有幺 C* 代数，$\alpha$ 为点范数连续流，$\omega$ 为逆温 $\beta\ne0$ 的 KMS 态。记

$$
N_\omega=\{a:\omega(a^*a)=0\},
$$

以及 GNS 三元组 $(\pi,\mathcal H,\Omega)$。由前章知 $\omega$ 不变，故存在强连续幺正群 $U_t=e^{itL}$，满足 $U_t\pi(a)\Omega=\pi(\alpha_t(a))\Omega$、$L\Omega=0$。$L$ 为自伴算子。

**命题 109.1（零长度集合是双边理想）。** $N_\omega$ 是闭双边理想，等于 $\ker\pi$。相应商 $A/N_\omega$ 上诱导的态忠实。

**证明。** 一般态的 GNS 构造已说明 $N_\omega=\{a:\pi(a)\Omega=0\}$ 是闭左理想。现设 $a\in N_\omega$、$b\in A_{\rm an}$。用 KMS 公式第一因子 $b^*$ 和第二因子 $a^*ab$ 得

$$
\omega((ab)^*(ab))=\omega(a^*ab\,\alpha_{i\beta}(b^*)).
$$

右端可写为 $\omega(a^*ac)$，其中 $c=b\alpha_{i\beta}(b^*)\in A$。由态的 Cauchy–Schwarz 不等式，

$$
|\omega(a^*ac)|^2\le\omega(a^*a)\omega(c^*a^*ac)=0.
$$

故 $ab\in N_\omega$。由解析元稠密及闭性，对任意 $b\in A$ 也成立。若 $a\in N_\omega$，则 $\pi(a)\pi(b)\Omega=\pi(ab)\Omega=0$ 对所有 $b$ 成立，循环性推出 $\pi(a)=0$；反向显然。正泛函经过商给出良定义的态（或直接用 GNS 表示上的向量态），若其在某个商元素的平方范数取零，则代表属于 $N_\omega$，商元素为零。证毕。

注意这不说明 $\omega$ 在原代数忠实。只有 $\ker\pi=0$ 时才如此。若 $A$ 是简单代数，因态非零，双边理想性质确实立即推出忠实性。

## 109.2　半个虚时间给出反幺正变换

下文用 $\Lambda(a)=\pi(a)\Omega$ 简化记号；内积对第二变量线性。解析元给出的向量 $\Lambda(A_{\rm an})$ 范数稠密。

**命题 109.2（半时间共轭）。** 在解析向量上定义

$$
J\Lambda(a)=\Lambda(\alpha_{i\beta/2}(a^*)).
$$

该式良定义并延拓为 $\mathcal H$ 上的反幺正对合，即 $J$ 共轭线性、$\|J\xi\|=\|\xi\|$、$J^2=I$。

**证明。** 若 $a$ 整解析，由复时间星关系及命题 108.1 的解析不变性，

$$
\begin{aligned}
\|\Lambda(\alpha_{i\beta/2}(a^*))\|^2
&=\omega(\alpha_{-i\beta/2}(a)\alpha_{i\beta/2}(a^*))\\
&=\omega(a\alpha_{i\beta}(a^*))\\
&=\omega(a^*a).
\end{aligned}
$$

第二式是将解析乘积整体施加 $\alpha_{i\beta/2}$，第三式用 KMS 关系（第一因子为 $a^*$）。因此公式保范数且在两个代表给相同向量时给相同输出。取星使变换共轭线性。再用复时间星关系及群律得到

$$
J^2\Lambda(a)=\Lambda(\alpha_{i\beta/2}(\alpha_{i\beta/2}(a^*)^*))=\Lambda(a).
$$

稠密空间中延拓的等距变换仍满足对合关系，从而满射且反幺正。证毕。

**定理 109.3（解析右乘的有界性）。** 对每个 $b\in A_{\rm an}$，公式 $R_b\Lambda(a)=\Lambda(ab)$ 对任意 $a\in A$ 良定义并给稠密空间上的算子，其有界延拓满足

$$
R_b=J\pi\big(\alpha_{-i\beta/2}(b)^*\big)J,\qquad
\|R_b\|\le\|\alpha_{-i\beta/2}(b)\|.
$$

且 $R_b$ 与每个 $\pi(c)$ 对易。

**证明。** 对 $a,c\in A_{\rm an}$，逐次使用 $J$ 定义得

$$
J\pi(c^*)J\Lambda(a)
=\Lambda\big(\alpha_{i\beta/2}(\alpha_{-i\beta/2}(a)c)\big)
=\Lambda(a\alpha_{i\beta/2}(c)).
$$

令 $c=\alpha_{-i\beta/2}(b)$ 得右乘公式。右端确为有界线性算子，范数界来自反幺正性和 $\pi$ 的收缩性。这已经给出解析 $a$ 的等式。对任意 $a\in A$，取解析 $a_n\to a$，两侧由有界性及乘法的连续性收敛，故同一等式也成立，良定义无需另加假设。对 $\Lambda(a)$ 计算左右乘，$(ca)b=c(ab)$，稠密性推出对易。证毕。

这里 $\|R_b\|$ 的控制用的是经过半个虚时间平移的范数，而不是直接用 $\|b\|$。非迹 KMS 情形下这两个范数可以差得很大。

## 109.3　循环向量在弱闭包内分离

设 $M=\pi(A)''$ 为 GNS 表示生成的 von Neumann 代数。右乘公式已经说明一个具体事实：$M'$ 具有大量能作用于同一向量的有界算子。

**推论 109.4（分离性）。** $\Omega$ 同时是 $M$ 的循环向量和分离向量。即若 $x\in M$ 且 $x\Omega=0$，则 $x=0$。

**证明。** 循环性来自 GNS。因 $\pi(A)'=M'$，解析右乘 $R_b$ 属于 $M'$。又 $R_b\Omega=\Lambda(b)$，这样的向量稠密。如果 $x\Omega=0$，就有 $xR_b\Omega=R_bx\Omega=0$；于是 $x$ 在稠密子空间上为零，结论成立。证毕。

因此 GNS 向量态在 $M$ 上不仅正规，而且忠实：若 $x\ge0$ 且 $\langle\Omega,x\Omega\rangle=0$，则 $x^{1/2}\Omega=0$，分离性推出 $x^{1/2}=0$。这比仅证明商 C* 代数上忠实更强，弱算子闭包没有引入额外的不可见正元。

## 109.4　闭 Tomita 算子的显式形式

设 $S_0$ 在稠密子空间 $\Lambda(A)$ 上由 $S_0\Lambda(a)=\Lambda(a^*)$ 给出。由于 $N_\omega=\ker\pi$ 为星理想，该公式良定义。又设 $S_M$ 在 $M\Omega$ 上由 $S_M(x\Omega)=x^*\Omega$ 定义，由分离性良定义。以下证明二者的闭包相同，并具体求出其正部分。

**定理 109.5（KMS 模算子）。** $S_0$ 与 $S_M$ 可闭，闭包均为

$$
S=J e^{-\beta L/2}.
$$

因此 Tomita 算子的极分解 $S=J\Delta^{1/2}$ 中，$\Delta=e^{-\beta L}$，其中指数通过自伴算子的谱演算定义，可为无界正自伴算子。它的模幺正群满足

$$
\Delta^{it}\pi(a)\Delta^{-it}=\pi(\alpha_{-\beta t}(a)).
$$

**证明。** 首先对 $a\in A_{\rm an}$，由强连续幺正群的谱定理，令 $P_n=1_{[-n,n]}(L)$。函数 $z\mapsto e^{izL}P_n\Lambda(a)$ 全纯；它与 $z\mapsto P_n\Lambda(\alpha_z(a))$ 在实轴一致，因此对 $z=i\beta/2$，

$$
e^{-\beta L/2}P_n\Lambda(a)=P_n\Lambda(\alpha_{i\beta/2}(a)).
$$

右侧范数不超过 $\|\Lambda(\alpha_{i\beta/2}(a))\|$，由谱积分单调收敛，$\Lambda(a)\in\mathcal D(e^{-\beta L/2})$，且 $e^{-\beta L/2}\Lambda(a)=\Lambda(\alpha_{i\beta/2}(a))$。应用命题 109.2 得 $J e^{-\beta L/2}\Lambda(a)=\Lambda(a^*)$。记闭算子 $T=e^{-\beta L/2}$。

接着说明这些解析向量是 $T$ 的图范数核。谱算子 $G_\varepsilon=e^{-\varepsilon^2 L^2/4}$ 有界，$TG_\varepsilon$ 也有界，因为实函数 $e^{-\beta s/2-\varepsilon^2s^2/4}$ 有界。对任意 $\xi\in\mathcal D(T)$，$G_\varepsilon\xi\to\xi$ 及 $TG_\varepsilon\xi\to T\xi$ 由谱测度支配收敛得到。固定 $\varepsilon$，可用 $\Lambda(a_n)\to\xi$ 逼近，且

$$
G_\varepsilon\Lambda(a_n)=\Lambda((a_n)_\varepsilon).
$$

此式由高斯 Fourier 变换 $\int g_\varepsilon(t)e^{its}\,dt=e^{-\varepsilon^2s^2/4}$ 和 $U_t$ 的谱定理给出；在向量积分中交换谱积分可由有界函数及有限谱测度保证。右侧是解析向量。因为 $G_\varepsilon$ 与 $TG_\varepsilon$ 有界，该向量同时逼近 $G_\varepsilon\xi$ 及相应的 $T$ 值。这证明图范数核结论。

现对任意 $a\in A$，其高斯平滑 $a_\varepsilon$ 和 $(a_\varepsilon)^*=(a^*)_\varepsilon$ 皆分别范数趋向 $a,a^*$。所以 $\Lambda(a_\varepsilon)\to\Lambda(a)$ 且 $JT\Lambda(a_\varepsilon)=\Lambda((a_\varepsilon)^*)\to\Lambda(a^*)$。由于 $JT$ 闭，$S_0\subset JT$。解析向量是图范数核，故 $\overline{S_0}=JT$。

再证明 $S_M$ 的闭包相同。由 Kaplansky 稠密定理的有界强星逼近形式（这里作为输入），对 $x\in M$，存在 $\pi(A)$ 中有界网 $y_j$ 使 $y_j\to x$、$y_j^*\to x^*$ 均为强算子收敛。也可分别以有界自伴网逼近 $x$ 的实部和虚部再相加。选 $a_j\in A$ 满足 $\pi(a_j)=y_j$，则 $\Lambda(a_j)\to x\Omega$、$\Lambda(a_j^*)\to x^*\Omega$。由 $JT$ 闭及上式，$S_M\subset JT$。而 $S_0\subset S_M$，所以两者的闭包恰相等。

最后 $T$ 正自伴且零核、值域稠密（谱函数处处严格正）；$J$ 反幺正，因此 $JT$ 忠实给出极分解，正部分平方为 $\Delta=T^2=e^{-\beta L}$。谱演算给 $\Delta^{it}=e^{-i\beta t L}=U_{-\beta t}$，再用 GNS 协变式即得结论。证毕。

特别注意时间比例与符号：在这里选用 $\omega(ab)=\omega(b\alpha_{i\beta}(a))$，且 $U_t=e^{itL}$，所以模群是原流的 $-\beta t$ 时间。若 KMS 定义改用另一号法，比例号也随之改变。本章没有假设 $\Delta$ 有界，更没有把 $L$ 代入原 C* 代数中的内共轭来代替 GNS 构造。

## 习题

[查看本章题解](SOLUTIONS.md#第一百零九章)

<div data-mb-exercise="ch109-ex01">

**练习 109.1（非忠实原态与忠实商）。** 令 $A=M_2(\mathbb C)\oplus M_3(\mathbb C)$，流恒等，取 $\omega(a,b)=\operatorname{Tr}(a)/2$。判定它对哪些非零实逆温为 KMS 态，计算零长度理想及 GNS 忠实商。

</div>

<div data-mb-exercise="ch109-ex02">

**练习 109.2（右乘的范数确实改变）。** 令 $A=M_2(\mathbb C)$，$H=\operatorname{diag}(0,1)$，$\beta=\log2$，在对应忠实 Gibbs 态的 HS 实现中计算 $R_{E_{21}}$ 的具体公式与算子范数，核对定理 109.3 的界。

</div>

<div data-mb-exercise="ch109-ex03">

**练习 109.3（矩阵模谱）。** 对上题，计算 $L$、$\Delta$ 在四个矩阵单位上的本征值，并说明 HS 空间中 $J$ 为什么就是取共轭转置。

</div>

<div data-mb-exercise="ch109-ex04">

**练习 109.4（模算子可能无界）。** 在 $\mathcal H=\ell^2(\mathbb Z)$ 的抽象自伴生成元 $Le_n=ne_n$ 上，对 $\beta>0$，求 $T=e^{-\beta L/2}$ 的定义域。为什么 Gaussian $G_\varepsilon$ 是有界的且 $TG_\varepsilon$ 仍有界？本题只考察谱计算，不要求构造以此为 KMS 实现者的 C* 代数。

</div>

<div data-mb-exercise="ch109-ex05">

**练习 109.5（解析右乘的非交换次序）。** 对 $b,c\in A_{\rm an}$，证明 $R_bR_c=R_{cb}$ 及 $R_b^*=R_{\alpha_{i\beta}(b^*)}$。验证为什么不能通常把 $b\mapsto R_b$ 直接称为星表示。

</div>
