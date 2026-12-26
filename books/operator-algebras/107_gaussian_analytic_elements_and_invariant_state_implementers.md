# 第一百零七章　用高斯积分建立解析观测量与不变态的幺正演化

一个实时间自同构流可以拥有无界生成元，却仍有大量能延拓到复时间的特殊观测量。复时间不是另一族全代数上的有界自同构；它只在满足足够正则性条件的元素上有定义。这种区分对热平衡条件、模理论以及演化的谱分析十分关键。本章使用高斯平滑直接构造解析元素，证明这些元素不只是范数稠密，还能在生成元的图范数中逼近原来的可微观测量。随后考虑一个保持不变的态，说明为何代数上的自同构流能在该态的 GNS 希尔伯特空间中由一族强连续幺正算子实现，即使原先的流没有给定任何具体的哈密顿量。

## 107.1　高斯滤波给出整函数轨道

沿用前章的 $A,\alpha_t,\delta$，固定 $\varepsilon>0$，记

$$
g_\varepsilon(s)=(\sqrt\pi\,\varepsilon)^{-1}e^{-s^2/\varepsilon^2},\qquad
a_\varepsilon=\int_{\mathbb R}g_\varepsilon(s)\alpha_s(a)\,ds.
$$

定义整解析元素为实轨道 $t\mapsto\alpha_t(b)$ 能延拓成范数全纯函数 $F_b:\mathbb C\to A$ 的 $b\in A$。全纯指复差商在范数中收敛；由连续线性泛函及标量解析唯一性，延拓若存在则唯一。我们简记 $\alpha_z(b)=F_b(z)$，但不把 $\alpha_z$ 定义到整个 $A$ 上。

**命题 107.1（高斯平滑）。** 每个 $a_\varepsilon$ 都是整解析元素，且

$$
F_{a_\varepsilon}(z)
=\frac1{\sqrt\pi\,\varepsilon}\int_{\mathbb R}e^{-(s-z)^2/\varepsilon^2}\alpha_s(a)\,ds,
\qquad
\|F_{a_\varepsilon}(x+iy)\|\le e^{y^2/\varepsilon^2}\|a\|.
$$

当 $\varepsilon\downarrow0$ 时，$a_\varepsilon\to a$。

**证明。** 对任意紧复区域，核函数及其各阶 $z$ 导数由实轴上多项式乘以一个可积的高斯函数支配。因此积分在范数中存在，且差商或幂级数可在积分内取极限，得到全纯性。核的绝对值为 $e^{y^2/\varepsilon^2}e^{-(s-x)^2/\varepsilon^2}$，积分得估计。实 $z=t$ 时，代换 $s=r+t$ 得 $F_{a_\varepsilon}(t)=\alpha_t(a_\varepsilon)$。

最后

$$
\|a_\varepsilon-a\|\le\int_{\mathbb R}g_\varepsilon(s)\|\alpha_s(a)-a\|\,ds.
$$

对足够小的 $|s|$，第二个因子小；其余地方用 $2\|a\|$ 控制，而高斯尾积分随 $\varepsilon\downarrow0$ 趋零。证毕。

整解析元素的稠密性至此已证明。估计还说明复时间延拓不能一般保持范数。例如 $z=iy$ 后，增长因子随 $\varepsilon$ 改变，无法给出整个单位球上一致的界。

## 107.2　解析星代数与图范数核

**命题 107.2（复时间运算的正确形式）。** 整解析元素集合 $A_{\rm an}$ 为星子代数。对 $b,c\in A_{\rm an}$ 和 $z,w\in\mathbb C$，

$$
\alpha_z(bc)=\alpha_z(b)\alpha_z(c),\qquad
\alpha_z(b^*)=\alpha_{\bar z}(b)^*,\qquad
\alpha_z(\alpha_w(b))=\alpha_{z+w}(b).
$$

最后一个等式同时断言 $\alpha_w(b)$ 也是整解析元素。

**证明。** Banach 代数乘法连续且双线性，故两个全纯函数的乘积全纯；$z\mapsto F_b(\bar z)^*$ 也是全纯，因为取星为共轭线性且连续。这些函数与所需实轨道一致，所以得到前两式。固定实 $t$，$\alpha_t(F_b(z))$ 与 $F_b(t+z)$ 都全纯且在实轴一致，因此对每个 $w$ 有 $\alpha_t(F_b(w))=F_b(t+w)$。后者的右侧本身对 $t$ 的复延拓全纯，于是第三式成立。证毕。

注意 $\alpha_{iy}(b^*)=\alpha_{-iy}(b)^*$ 而非一般的 $\alpha_{iy}(b)^*$。所以虚时间变换虽保持乘法，却不一般保持星运算，不能作为实时间等距星自同构使用。

**命题 107.3（高斯解析核）。** 若 $b\in\mathcal D(\delta)$，则

$$
\delta b_\varepsilon=(\delta b)_\varepsilon,\qquad
\|b_\varepsilon-b\|+\|\delta b_\varepsilon-\delta b\|\longrightarrow0.
$$

更一般地，若 $b\in\mathcal D(\delta^k)$，则对 $0\le j\le k$ 有 $\delta^j b_\varepsilon=(\delta^j b)_\varepsilon$，同时收敛到相应 $\delta^j b$。每个整解析元素都在所有 $\mathcal D(\delta^j)$ 中，且 $F_b^{(j)}(z)=\alpha_z(\delta^j b)$。

**证明。** 首先，$\alpha_h(b_\varepsilon)$ 的差商是对 $\alpha_h(b)$ 的差商施加范数至多一的高斯积分算子，故第一等式由范数极限得到；收敛性逐项由命题 107.1。重复该论证可得各阶式。对一般整解析元素，由 $F'_b(0)$ 得 $\delta b$，且实 $t$ 时 $F'_b(t)=\alpha_t(\delta b)$，因而 $F'_b$ 是 $\delta b$ 的整延拓。递归即得各阶关系。证毕。

这表明 $A_{\rm an}$ 是生成元的核：生成元限制到该稠密子空间后再取闭包，恰恢复原生成元，因为每个定义域元素均存在以上的图范数逼近。不要把这里的核与零空间 $\ker\delta$ 混淆。类似结论对各阶图范数同时成立。

## 107.3　不变态诱导的 GNS 幺正流

设 $\omega$ 是 $A$ 上的态，并且 $\omega\circ\alpha_t=\omega$ 对所有实 $t$ 成立。假定 $A$ 含幺以便采用 GNS 循环向量 $\Omega$；记其表示为 $(\pi,\mathcal H,\Omega)$，内积取第二变量线性，故

$$
\langle\pi(a)\Omega,\pi(b)\Omega\rangle=\omega(a^*b).
$$

**定理 107.4（保持态的幺正实现）。** 在稠密子空间 $\pi(A)\Omega$ 上定义

$$
U_t\pi(a)\Omega=\pi(\alpha_t(a))\Omega.
$$

它良定义并延拓为唯一的强连续幺正群，满足

$$
U_t\Omega=\Omega,\qquad U_t\pi(a)U_t^*=\pi(\alpha_t(a)).
$$

反之，若幺正群在该 GNS 空间中满足这两个关系，则该态不变。

**证明。** 不变性和星自同构性质给出

$$
\|\pi(\alpha_t(a))\Omega\|^2=\omega(\alpha_t(a^*a))=\omega(a^*a).
$$

故等式不依赖于向量的代表，并保持范数和内积。逆变换由 $-t$ 给出，因此延拓为幺正算子，群性质自稠密子空间传递。强连续性在循环向量生成的稠密子空间上由

$$
\|\pi(\alpha_t(a)-a)\Omega\|\le\|\alpha_t(a)-a\|
$$

得到，再借幺正算子范数一推广到所有向量。单位固定给出 $U_t\Omega=\Omega$；对 $\pi(b)\Omega$ 计算共轭 $\pi(a)$，得到 $\pi(\alpha_t(a)b)\Omega$，故协变等式成立。反向令协变等式的两侧对 $\Omega$ 取态，即 $\omega(\alpha_t(a))=\omega(a)$。证毕。

由 Stone 定理，强连续幺正群具有一个自伴生成元 $L$ 使 $U_t=e^{itL}$。对 $a\in\mathcal D(\delta)$，差商公式表明

$$
\pi(a)\Omega\in\mathcal D(L),\qquad iL\pi(a)\Omega=\pi(\delta a)\Omega.
$$

又 $L\Omega=0$。这不要求 $L$ 有界，也不要求 $L$ 是代数中的一个观测量。若 $b\in A_{\rm an}$，则 $z\mapsto\pi(\alpha_z(b))\Omega$ 给出向量的整解析轨道，因而这类向量范数稠密；实际有界的实时间群仍是 $U_t$，不据此直接定义全空间上的 $e^{izL}$。

## 107.4　矩阵与圆周的两种实现

令 $A=M_n(\mathbb C)$，$\alpha_t=\operatorname{Ad}(e^{itH})$，$H=H^*$。每个矩阵都整解析，延拓为 $e^{izH}ae^{-izH}$。态 $\omega(a)=\operatorname{Tr}(\rho a)$（$\rho\ge0$、$\operatorname{Tr}\rho=1$）不变当且仅当 $[\rho,H]=0$。事实上，迹配对非退化使不变性等价于 $e^{-itH}\rho e^{itH}=\rho$ 对所有 $t$ 成立；求导给必要性，幂级数给充分性。

若 $\rho$ 忠实，GNS 空间可以识别为 Hilbert–Schmidt 空间，通过 $\pi(a)\Omega\mapsto a\rho^{1/2}$；表示为左乘，$\Omega$ 对应 $\rho^{1/2}$。由 $\rho$ 与 $H$ 对易，$U_t(X)=e^{itH}Xe^{-itH}$，故 $L(X)=HX-XH$。即使 $H$ 为正，$L$ 也可能有负谱。例如具有两个不同能量本征值的 $H$，两个方向的非对角矩阵单位给互为相反数的本征值。

圆周平移的归一化积分态也是不变态。GNS 空间为 $L^2(\mathbb T,d\theta/2\pi)$，表示是函数乘法，$U_t$ 是平移。在 Fourier 基 $f_n=e^{in\theta}$ 上有 $U_t f_n=e^{int}f_n$，故 $Lf_n=nf_n$；正与负任意大的本征值在同一实现中出现。高斯滤波将该 Fourier 模态乘以 $e^{-n^2\varepsilon^2/4}$，显式抑制高频。实时间演化等距与虚时间高频增长并不冲突。

## 习题

[查看本章题解](SOLUTIONS.md#第一百零七章)

<div data-mb-exercise="ch107-ex01">

**练习 107.1（复时间的星运算边界）。** 对 $H=\operatorname{diag}(0,2)$ 的内流，求 $\alpha_{iy}(E_{12})$ 和 $\alpha_{iy}(E_{21})$。验证正确的星关系，并判断 $y\ne0$ 时是否等距。

</div>

<div data-mb-exercise="ch107-ex02">

**练习 107.2（滤波的二次合成）。** 证明 $(a_\varepsilon)_\eta=a_{\sqrt{\varepsilon^2+\eta^2}}$，要求同时说明怎样交换范数积分。

</div>

<div data-mb-exercise="ch107-ex03">

**练习 107.3（图范数稠密不是零空间稠密）。** 用圆周的 $f_1(e^{i\theta})=e^{i\theta}$ 计算它的高斯滤波及相应生成元，证明滤波没有把它变成固定点。

</div>

<div data-mb-exercise="ch107-ex04">

**练习 107.4（不变密度及实现者的谱）。** 令 $H=\operatorname{diag}(0,1,3)$，$\rho=\operatorname{diag}(1,2,3)/6$。证明该态不变，计算 Hilbert–Schmidt 实现者 $L$ 的谱及特征向量，检查 $L\Omega=0$。

</div>

<div data-mb-exercise="ch107-ex05">

**练习 107.5（没有不变性时的失败）。** 在 $M_2(\mathbb C)$ 上取 $H=\operatorname{diag}(0,1)$ 和纯态 $\omega(a)=\langle\xi,a\xi\rangle$，$\xi=(1,1)^T/\sqrt2$。构造一个矩阵 $a$ 使 $\pi(a)\Omega=0$ 但 $\pi(\alpha_\pi(a))\Omega\ne0$，因此定理 107.4 的公式甚至不良定义。

</div>
