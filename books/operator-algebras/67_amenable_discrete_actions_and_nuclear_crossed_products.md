# 第六十七章　Følner 窗口怎样保住交叉积的全部协变表示

约化交叉积选择的是正则矩阵实现，但可能还有别的协变表示给某个有限和读出更大的范数。对于群自身，第五十一章使用小边界窗口排除了这种差异。当群同时改变一个观测量代数时，能否仍把任意协变表示吸收到正则实现，并用有限窗口完成来回的完全正逼近？本章给出对应的两个构造及其核性结论。

## 67.1　全交叉积与吸收协变表示

沿用[第六十六章](66_discrete_crossed_products_and_fourier_coefficients.md)的非零含幺代数 $\mathcal A$、离散群 $G$ 及作用 $\alpha$。对代数交叉积定义全范数
$$
\left\|\sum_g a_g u_g\right\|_u
=\sup_{(\pi,U)}\left\|\sum_g\pi(a_g)U_g\right\|,
$$
其中取遍所有协变表示。每个测试值都不超过 $\sum_g\|a_g\|$，而忠实正则表示提供一个真正的范数下界，所以这是 $C^*$ 范数；各测试的 $C^*$ 恒等式在取上确界后保持。记其完备化为 $\mathcal A\rtimes_\alpha G$。每张协变表示按定义对这个范数收缩，唯一延拓成全交叉积的表示；反过来限制到两份生成结构即得到协变表示。

因为约化范数不超过全范数，存在自然满星同态从全交叉积到约化交叉积；满射性来自包含所有代数有限和的稠密像，以及星同态的闭值域性质。

**定理 67.1（Følner 条件下全范数等于约化范数）。** 若 $G$ 满足[第五十一章](51_discrete_group_cstar_algebras_and_folner_approximation.md)的 Følner 条件，则对任意作用 $\alpha$，自然满星同态 $\mathcal A\rtimes_\alpha G\to\mathcal A\rtimes_{\alpha,r}G$ 是等距星同构。本章只用该窗口条件，不证明它与群可平均性其他定义的等价。

**证明。** 给任意协变表示 $(\pi,U)$，在 $H\otimes\ell^2(G)$ 上让 $\pi(a)\otimes I$ 和 $U_g\otimes\lambda_g$ 作用。它们仍满足协变关系，因为第二因子的酉元与第一因子的算子交换。定义酉变换
$$
W(\xi\otimes\delta_t)=U_{t^{-1}}\xi\otimes\delta_t .
$$
这是逐坐标的酉变换。逐项计算，
$$
W(\pi(a)\otimes I)W^*(\xi\otimes\delta_t)
=\pi(\alpha_{t^{-1}}(a))\xi\otimes\delta_t,
$$
并且 $W(U_g\otimes\lambda_g)W^*=I\otimes\lambda_g$，因为在坐标 $t$ 上附加的三个群算子满足 $U_{(gt)^{-1}}U_g U_t=I$。在这套坐标下恰是由 $\pi$ 构造的正则实现。由定理 66.1，即使 $\pi$ 不忠实，也有
$$
\left\|\sum_g \pi(a_g)U_g\otimes\lambda_g\right\|\le\left\|\sum_g a_g u_g\right\|_r .
$$

对非空有限窗口 $F$，取 $\zeta_F=|F|^{-1/2}\sum_{t\in F}\delta_t$，用 $\xi\mapsto \xi\otimes\zeta_F$ 压缩。所得不等式为
$$
\left\|\sum_g \frac{|gF\cap F|}{|F|}\,\pi(a_g)U_g\right\|
\le\left\|\sum_g a_g u_g\right\|_r .
$$
Følner 条件让有限和中每个权重同时任意接近一，而差的范数至多为 $\sum_g\|a_g\|(1-|gF\cap F|/|F|)$。故 $\|\sum_g\pi(a_g)U_g\|\le\|x\|_r$ 对每个协变表示成立，取上确界得全范数不超过约化范数。另一方向早已成立，完备化后得到等距星同构。

## 67.2　有限窗口的两张完全正图

**命题 67.2（交叉积窗口复合公式）。** 对非空有限 $F\subset G$，存在含幺完全正映射
$$
\mathcal A\rtimes_{\alpha,r}G
\xrightarrow{\ \phi_F\ }M_{|F|}(\mathcal A)
\xrightarrow{\ \psi_F\ }\mathcal A\rtimes_{\alpha,r}G,
$$
使
$$
\psi_F\phi_F(a u_g)=\frac{|gF\cap F|}{|F|}a u_g .
\tag{67.1}
$$

**证明。** 第一张图就是定理 66.1 的有限坐标压缩，并采用内在矩阵代数识别。在有限和上，其条目由 (66.3) 给出；由连续性可延到完备化，值域仍在闭的 $M_{|F|}(\mathcal A)$ 内。各矩阵阶数上的正性由复制等距包含后的压缩得到，所以它含幺完全正。

第二张图定义为
$$
\psi_F([b_{st}])=\frac1{|F|}\sum_{s,t\in F}u_s b_{st}u_t^*.
$$
先把 $[b_{st}]$ 嵌入约化交叉积上的矩阵代数，再以行 $|F|^{-1/2}(u_s)_{s\in F}$ 夹乘与其伴随，得到这张图。因此所有矩阵阶数都保持正性，而且行乘自身伴随为单位，故它含幺。对单个 $a u_g$，$\phi_F$ 在 $(s,t)$ 条目为 $\alpha_{s^{-1}}(a)$ 若 $s=gt$，否则为零。由协变关系，
$$
u_s\alpha_{s^{-1}}(a)u_t^*=a u_{st^{-1}}=a u_g
\qquad(s=gt).
$$
这样的 $(s,t)\in F^2$ 有 $|gF\cap F|$ 个，得到 (67.1)。

## 67.3　原代数可由矩阵逼近时，交叉积也可以

**定理 67.3（核性的窗口判据）。** 假设 $G$ 满足 Følner 条件，且 $\mathcal A$ 满足[第四十九章](49_completely_positive_approximation_and_nuclearity.md)中 (49.2) 的含幺完全正矩阵逼近性质，则约化交叉积也满足这个性质，因而是核代数。由定理 67.1，全交叉积亦有相同结论。

**证明。** 给交叉积中的有限集 $K$ 与误差 $\varepsilon>0$。先对每个 $x\in K$ 选代数交叉积元素 $x_0$，使 $\|x-x_0\|<\varepsilon/6$。将各 $x_0$ 的群支撑并成有限集，由 Følner 条件选择同一个窗口 $F$。依据 (67.1)，让各 $x_0$ 上 $\|\psi_F\phi_F(x_0)-x_0\|<\varepsilon/3$。由于两图均为收缩，就有
$$
\|\psi_F\phi_F(x)-x\|<2\varepsilon/3\qquad(x\in K).
$$
目前中间代数仍是 $M_{|F|}(\mathcal A)$，未必有限维。把各 $\phi_F(x)$ 的全部有限矩阵条目并成 $\mathcal A$ 的一个有限集，对它使用 (49.2)，得到 $\mathcal A\xrightarrow{\theta}M_n\xrightarrow{\eta}\mathcal A$，使每条目经 $\eta\theta$ 的误差小于 $\varepsilon/(3|F|^2)$。

将两张图逐条目作用于 $M_{|F|}$ 上，得到含幺完全正的
$$
M_{|F|}(\mathcal A)\xrightarrow{\ \theta^{(|F|)}\ }M_{|F|n}(\mathbb C)
\xrightarrow{\ \eta^{(|F|)}\ }M_{|F|}(\mathcal A).
$$
完全正性来自任意阶数再放大等效于原来的某一矩阵阶数，再按矩阵指标重排。矩阵误差范数至多为全部条目的范数和，所以这次复合在每个 $\phi_F(x)$ 上误差小于 $\varepsilon/3$。最后在两端接回 $\phi_F,\psi_F$，由范数收缩性，整体误差小于 $\varepsilon/3+2\varepsilon/3=\varepsilon$。此时中间确实是有限矩阵代数，故满足 (49.2)，核性由定理 49.3 得到。

## 习题

[查看本章题解](SOLUTIONS.md#第六十七章)

<div data-mb-exercise="ch67-ex01">

**练习 67.1（有限群作用在自己身上）。** 设 $G$ 有限，$\mathcal A=C(G)$，作用为 $\alpha_g(f)(t)=f(g^{-1}t)$。利用 $C(G)$ 的坐标乘法与左平移构造协变表示，证明约化交叉积等距星同构于 $M_{|G|}(\mathbb C)$。提示：用坐标指示函数和群平移生成矩阵单位，并比较代数维数。

</div>

<div data-mb-exercise="ch67-ex02">

**练习 67.2（平凡作用恢复最大张量积）。** 当 $\alpha_g=\operatorname{id}$ 对每个 $g$ 成立时，证明全交叉积是 $\mathcal A\otimes_{\max}C^*(G)$，并说明若 $G$ 满足 Følner 条件，为什么这一结论与练习 66.1 一致。

</div>

<div data-mb-exercise="ch67-ex03">

**练习 67.3（整数作用的窗口误差）。** 令 $G=\mathbb Z$，$\alpha$ 为任意作用，$F_N=\{0,\ldots,N-1\}$。对有限和 $x=\sum_k a_k u_k$，求 (67.1) 中每个系数的倍率，并证明 $\|\psi_{F_N}\phi_{F_N}(x)-x\|_r\le N^{-1}\sum_k |k|\|a_k\|$。

</div>

<div data-mb-exercise="ch67-ex04">

**练习 67.4（旋转代数成为核代数）。** $\mathbb Z$ 通过任意固定角度的圆周旋转，作用于 $C(\mathbb T)$。使用第四十九章的完全正逼近和定理 67.3，证明这一交叉积是核代数。此处需要旋转角度为无理数倍圆周吗？

</div>

<div data-mb-exercise="ch67-ex05">

**练习 67.5（窗口复合不改变常数项）。** 对任意非空有限 $F$ 证明 $E(\psi_F([b_{st}]))=|F|^{-1}\sum_{s\in F}\alpha_s(b_{ss})$，并推出 $E\psi_F\phi_F=E$。若窗口只有一个群元素，进一步求整个复合 $\psi_F\phi_F$。

</div>
