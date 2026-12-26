# 第六十六章　当群不断改变观测量，怎样建立交叉积

第五十一章只给每个群元素分配了一个平移算子。现在还给定一个观测量代数，并要求群的平移可以改变这个代数里的元素。交叉积将这两份结构放入同一算子代数；在正则实现中，群坐标的矩阵条目仍能够读出原始系数。本章用这些条目确定约化范数，并构造一个对所有非零正元均能提供有效读数的条件期望。

## 66.1　作用与协变表示

设 $\mathcal A$ 为非零含幺 $C^*$ 代数，$G$ 为离散群。**作用** $\alpha:G\to\operatorname{Aut}(\mathcal A)$ 是群同态，即 $\alpha_g$ 为含幺星自同构，$\alpha_g\alpha_h=\alpha_{gh}$、$\alpha_e=\operatorname{id}$。称 $(\pi,U)$ 为一个协变表示，若 $\pi:\mathcal A\to\mathcal B(H)$ 是含幺星表示、$U$ 为 $G$ 的酉表示，并满足
$$
U_g\pi(a)U_g^*=\pi(\alpha_g(a)) .
\tag{66.1}
$$

考虑形式有限和 $x=\sum_g a_g u_g$ 的复向量空间，乘法与伴随规定为
$$
(a_g u_g)(b_hu_h)=a_g\alpha_g(b_h)u_{gh},\qquad
(a_g u_g)^*=\alpha_{g^{-1}}(a_g^*)u_{g^{-1}} .
\tag{66.2}
$$
这是代数交叉积 $\mathcal A[G,\alpha]$：例如三项乘法的两种结合次序都给出 $a_g\alpha_g(b_h)\alpha_{gh}(c_k)u_{ghk}$；反序伴随由作用保持乘法、伴随和逆下标的公式得到。这些有限和按 (66.1) 送到 $\sum_g\pi(a_g)U_g$ 时，恰好保持 (66.2) 的全部运算。尤其 $a u_e$ 代表第一份代数，$Iu_g$ 代表群酉元。

## 66.2　正则矩阵实现给出约化范数

给 $\mathcal A$ 选一个忠实含幺等距表示 $\pi_0$ 到 $\mathcal B(H_0)$。在 $K=\ell^2(G,H_0)$ 上定义
$$
(\widetilde\pi_0(a)\xi)_s=\pi_0(\alpha_{s^{-1}}(a))\xi_s,\qquad
(V_g\xi)_s=\xi_{g^{-1}s}.
$$
第一份逐坐标作用，是含幺星表示，范数由 $\|\alpha_{s^{-1}}(a)\|=\|a\|$ 控制；第二份是置换坐标的酉表示。逐坐标计算 $(V_g\widetilde\pi_0(a)V_g^*\xi)_s=\pi_0(\alpha_{s^{-1}g}(a))\xi_s$，得到 (66.1)。设 $i_t:H_0\to K$ 为第 $t$ 个坐标的等距包含，则正则像 $\mathcal R(x)=\sum_g\widetilde\pi_0(a_g)V_g$ 的矩阵条目为
$$
i_s^*\mathcal R(x)i_t
=\pi_0(\alpha_{s^{-1}}(a_{st^{-1}})),
\tag{66.3}
$$
缺失系数按零处理。

**定理 66.1（约化交叉积与表示独立性）。** $\|x\|_r=\|\mathcal R(x)\|$ 是代数交叉积的 $C^*$ 范数，不依赖于忠实含幺表示 $\pi_0$ 的选择。若换成任意含幺表示 $\pi$ 按同样公式构造正则实现，其范数不会大于 $\|x\|_r$。

**证明。** 若 $\mathcal R(x)=0$，在式 (66.3) 中取 $s=e$、$t=g^{-1}$，得到 $\pi_0(a_g)=0$ 对每个 $g$ 成立，由忠实性知全体系数为零。因此 $\|x\|_r$ 是真范数；其 $C^*$ 性质来自协变表示。

对有限非空集合 $F\subset G$，将算子压缩到 $\ell^2(F,H_0)$。选择有限枚举，按 (66.3) 该压缩恰好是 $M_{|F|}(\mathcal A)$ 内矩阵 $[\alpha_{s^{-1}}(a_{st^{-1}})]_{s,t\in F}$ 的忠实矩阵表示，因此它的算子范数是该矩阵代数的内在范数，不依赖 $\pi_0$。随 $F$ 按包含关系增大，相应坐标投影强趋于恒等，固定算子的双侧压缩也强趋于原算子；由范数上界和向量极限的下界，它的算子范数等于全部有限压缩范数的上确界。故整个约化范数也与表示无关。

若使用一般 $\pi$，相应的同一个矩阵代数通过逐块星同态落在有限压缩空间中，其范数不会变大。所以每次有限压缩都不超过忠实实现的范数，再取上确界即得所述比较。

按这个范数完成得到约化交叉积 $\mathcal A\rtimes_{\alpha,r}G$，它具体是正则算子代数的范数闭包。下文用 $a,u_g$ 表示其中的两份嵌入，省去 $a u_e$ 和 $Iu_g$ 的记号。

## 66.3　一个对角条目与所有 Fourier 系数

**定理 66.2（忠实的规范条件期望）。** 约化交叉积上存在含幺完全正条件期望
$$
E:\mathcal A\rtimes_{\alpha,r}G\longrightarrow\mathcal A,
\qquad E\!\left(\sum_g a_g u_g\right)=a_e .
$$
每个 $T$ 的群系数 $\widehat T(g)=E(Tu_g^*)\in\mathcal A$ 唯一确定 $T$。并且 $E$ 忠实。

**证明。** 在有限和上，$i_e^*\mathcal R(x)i_e=\pi_0(a_e)$。压缩在算子范数下连续，且 $\pi_0(\mathcal A)$ 为范数闭，所以它在整个约化交叉积上的值都在 $\pi_0(\mathcal A)$ 内。用忠实表示识别回 $\mathcal A$ 即定义 $E$。含幺性和所有矩阵阶数的正性由压缩给出；目标代数的内在矩阵正性与其忠实具体表示中的正性一致。$E$ 在 $\mathcal A$ 上恒等，故是[第四十七章](47_injectivity_and_conditional_expectations.md)意义下的条件期望。

对有限和可核对 $E(xu_g^*)=a_g$，由范数连续性，(66.3) 对一般 $T$ 也成立，即
$$
i_s^* T i_t=\pi_0(\alpha_{s^{-1}}(\widehat T(st^{-1}))).
\tag{66.4}
$$
如果全部系数为零，则全部矩阵条目为零。有限坐标向量线性张成稠密，所以 $T=0$。两个算子的系数若相同，对差作这一步就得到相等。

特别地，取 $s=t$ 给 $i_t^*T i_t=\pi_0(\alpha_{t^{-1}}(E(T)))$。若 $E(T^*T)=0$，每个 $\|T i_t\xi\|^2=\langle\xi,i_t^*T^*T i_t\xi\rangle$ 都为零。故 $T$ 在每个坐标空间上消失，从而 $T=0$。对任意正元取平方根可见 $E$ 忠实。不需要群满足 Følner 条件，也不要求 $\mathcal A$ 预先带迹。

## 习题

[查看本章题解](SOLUTIONS.md#第六十六章)

<div data-mb-exercise="ch66-ex01">

**练习 66.1（平凡作用恢复空间张量积）。** 若 $\alpha_g=\operatorname{id}$ 对所有 $g$ 成立，证明约化交叉积就是 $\mathcal A\otimes_{\min}C_r^*(G)$。说明规范期望在简单张量 $a\otimes\lambda_g$ 上的读数。

</div>

<div data-mb-exercise="ch66-ex02">

**练习 66.2（系数给出范数的两道界）。** 对有限和 $x=\sum_g a_g u_g$，证明
$\max_g\|a_g\|\le\|x\|_r\le\sum_g\|a_g\|$。
若仅有一个非零项则两界相等。给一个有两个非零项、上界严格不取等的例子。

</div>

<div data-mb-exercise="ch66-ex03">

**练习 66.3（不变迹怎样延拓）。** 若 $\mathcal A$ 有忠实迹态 $\tau$，并且 $\tau\alpha_g=\tau$ 对所有 $g$ 成立，证明 $\tau\circ E$ 是约化交叉积的忠实迹态。

</div>

<div data-mb-exercise="ch66-ex04">

**练习 66.4（系数的乘积与伴随）。** 对两个有限和 $x=\sum_g a_g u_g$、$y=\sum_h b_hu_h$，求 $\widehat{xy}(k)$ 及 $\widehat{x^*}(k)$。若只 $x$ 为有限和、$y$ 是约化交叉积中的任意元，证明乘积系数公式仍成立（用 $\widehat y$ 代替 $b$）。不要假定两边无限系数总能任意相乘求和。

</div>

<div data-mb-exercise="ch66-ex05">

**练习 66.5（一个换位作用的正则实现）。** 设 $\mathcal A=\mathbb C^2$，$G=\mathbb Z/2\mathbb Z$ 的非单位元素 $s$ 交换两个坐标。用在第一坐标取值的表示构造定理 66.1 中的正则实现，求 $a=(a_1,a_2)$ 和 $u_s$ 的两个矩阵表达式。说明这张实现虽然最先选择的坐标表示不忠实，仍能保持此例的整个约化交叉积范数。

</div>
