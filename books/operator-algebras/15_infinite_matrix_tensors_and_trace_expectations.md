# 第十五章　把有限矩阵接成一个带迹的弱闭代数

把每张矩阵都张量一个二阶单位矩阵，大小翻倍，但归一化迹没有变。重复这个步骤得到的并还不是我们想要的闭代数：有些自然的极限不在任何一个有限矩阵层里。这里先用迹定义一套平方距离，在完备化得到的 Hilbert 空间上同时保留左乘和右乘。右乘看起来只是一项辅助结构，却能证明闭包中的迹不会漏掉任何正算子，也能把有限层的条件期望直接读成向量投影。

## 15.1　增加一个因子时，迹和平方范数都不变

令 $A_n=M_2(\mathbb C)^{\otimes n}$（$A_0=\mathbb C$），并以含幺同态 $A_n\to A_{n+1}$、$a\mapsto a\otimes I_2$ 视作递增链。每层用归一化迹 $\tau_n=2^{-n}\operatorname{Tr}$，则
$$
\tau_{n+1}(a\otimes I_2)=\tau_n(a),\qquad
\tau_{n+1}((a\otimes I_2)^*(a\otimes I_2))=\tau_n(a^*a).
$$
故代数并 $A_{\mathrm{fin}}=\bigcup_n A_n$ 上有良定义的迹 $\tau_{\mathrm{fin}}$，且 $\tau_{\mathrm{fin}}(a^*a)>0$ 对所有非零 $a$ 成立。在它上面取
$$
\langle\widehat a,\widehat b\rangle=\tau_{\mathrm{fin}}(a^*b),
\qquad \|\widehat a\|_2=\tau_{\mathrm{fin}}(a^*a)^{1/2},
$$
然后完备化得到 $H$。沿用第十四章对第二变量线性的内积约定。记 $\Omega=\widehat 1$，这是一个单位向量。这里的帽记号区分 Hilbert 空间向量与作用于空间的矩阵；完备化是关于平方范数做的，不是在这种范数下声称乘法仍是有界的。

对 $a\in A_{\mathrm{fin}}$，先在稠密子空间定义两个方向的乘法：
$$
L_a\widehat b=\widehat{ab},\qquad R_a\widehat b=\widehat{ba}.
$$
它们以 $\|a\|$ 为算子范数上界：左乘用 $a^*a\le\|a\|^2I$ 夹在 $b^*,b$ 间取迹，右乘用迹的循环性与 $aa^*\le\|a\|^2I$。同样由迹可知 $L_a^*=L_{a^*}, R_a^*=R_{a^*}$。两边乘法相互交换，$L_aL_b=L_{ab}$ 而 $R_aR_b=R_{ba}$。令
$$
\mathcal R=L(A_{\mathrm{fin}})''\subseteq\mathcal B(H).
$$
由[第八章双交换子定理](08_operator_topologies_and_the_bicommutant.md)，它是同一代数并的强、弱算子闭包。以后用 $A_n$ 也记它在左表示中的像；这个像是忠实的，因为非零局部矩阵并不杀掉 $\Omega$。

## 15.2　闭包里的迹为什么还是忠实的

**命题 15.1（向量迹）。** $\tau(x)=\langle\Omega,x\Omega\rangle$ 是 $\mathcal R$ 上的忠实正规迹态，并延拓各 $\tau_n$。

**证明。** 这是单位向量态，故正且在单位上取 $1$；在有限阶段上就是原迹。按[第十四章的迹类读数](14_trace_class_predual_and_ultraweak_continuity.md)，向量态是超弱连续的，所以正规。每个 $R_a$ 与 $L(A_{\mathrm{fin}})$ 交换，因此与 $\mathcal R$ 交换。若 $x\Omega=0$，则 $x R_a\Omega=R_a x\Omega=0$，而 $R_a\Omega=\widehat a$ 遍历稠密子空间，所以 $x=0$。这说明 $\Omega$ 是分离向量，进而 $\tau(x^*x)=\|x\Omega\|_2^2=0$ 蕴含 $x=0$，所求忠实性成立。

若 $a\in A_{\mathrm{fin}}$，则 $L_{a^*}\Omega=R_{a^*}\Omega$。利用内积伴随和右乘的交换关系，有
$$
\begin{aligned}
\tau(L_a x)&=\langle L_{a^*}\Omega,x\Omega\rangle\\
 &=\langle\Omega,R_a x\Omega\rangle
 =\langle\Omega,x R_a\Omega\rangle=\tau(xL_a).
\end{aligned}
$$
固定 $x$，两边关于另一因子的读数都由单个矩阵元给出，因而在强算子拓扑下连续。用局部矩阵的强稠密性，便得到 $\tau(yx)=\tau(xy)$ 对所有 $x,y\in\mathcal R$ 成立。这里不是将同一迹直接取在随意的无限矩阵上，而是先在指定表示中延拓向量读数，再验证循环性。此构造可对读 [Anantharaman 与 Popa，《An Introduction to II₁ Factors》§1.6](https://www.math.ucla.edu/~popa/Books/IIun.pdf#page=29)。

## 15.3　有限层的期望就是平方投影

令 $H_n=\{\widehat a:a\in A_n\}\subseteq H$，这是有限维闭子空间；令 $P_n$ 是正交投影。为避免和矩阵层的表示混淆，定义 $E_n(x)$ 为唯一的 $A_n$ 元素，使
$$
\widehat{E_n(x)}=P_n x\Omega .
\tag{15.1}
$$
等价地，右侧是用 $\mathcal R$ 中 $E_n(x)\Omega$ 表示该向量。

**定理 15.2（有限层条件期望和强收敛）。** $E_n:\mathcal R\to A_n$ 是含幺、正规、完全正且保迹的条件期望：固定 $A_n$，并满足 $E_n(a x b)=aE_n(x)b$ 对 $a,b\in A_n$ 成立。它满足 $\|E_n(x)\|\le\|x\|$，且对每个 $x$，$E_n(x)\to x$ 在强算子拓扑及强星拓扑下成立（后者还要求伴随强收敛）。

**证明。** 对 $b\in A_n$，$R_b$ 及伴随保持 $H_n$，因此和 $P_n$ 交换。由于 $x$ 与 $R_b$ 也交换，压缩得到
$$
P_n x\widehat b=P_n x R_b\Omega=R_b P_n x\Omega
=\widehat{E_n(x)b}.
\tag{15.2}
$$
也就是说，压缩 $P_n x|_{H_n}$ 正是左乘 $E_n(x)$ 在有限层 Hilbert 空间上的作用。有限矩阵的左乘算子范数就是矩阵范数：上界前面已证；下界取一个像向量为达到 $\|a\|$ 的单位向量的秩一右因子，再作平方范数的比值。故 (15.2) 立即给 $\|E_n(x)\|\le\|x\|$。

压缩保持正性，对矩阵级的块算子也一样：用 $H_n^{\oplus r}$ 上的正交投影做逐块压缩。放大后的有限左表示忠实，且反映正性：矩阵星代数的左表示按各列分解为标准表示的相同行为，或者用有限谱分解看非正特征值不会消失。因此 $E_n$ 完全正。正规性也由压缩得到，因为有限维输出的每个矩阵元都是原空间某个向量矩阵元，而这些是超弱连续的。若 $x\in A_n$，则 $x\Omega\in H_n$，投影不变；特别地固定单位。左、右乘 $A_n$ 都保持 $H_n$ 及其正交补，在 (15.1) 中移过 $P_n$ 就给双模性质。保迹来自 $P_n\Omega=\Omega$，所以 $\tau(E_n(x))=\langle\Omega,P_n x\Omega\rangle=\tau(x)$。

$P_n$ 随层数递增，子空间并稠密，所以 $P_n x\Omega\to x\Omega$。对稠密的右乘向量 $R_a\Omega$，利用左代数与右乘的交换关系，
$$
\|(E_n(x)-x)R_a\Omega\|_2
\le \|R_a\|\ \|(E_n(x)-x)\Omega\|_2\longrightarrow0 .
$$
由于算子范数有统一界，这个稠密子空间上的强收敛可推广到全部 $H$。最后压缩保持伴随，故对 $x^*$ 也应用同一论证即可。

## 15.4　局部张量上可以把尾部恰好算掉

若 $a\in A_n$，$b\in M_2(\mathbb C)^{\otimes r}$，则
$$
E_n(a\otimes b)=a\,2^{-r}\operatorname{Tr}(b).
\tag{15.3}
$$
由 (15.1) 与所有 $\widehat c$（$c\in A_n$）作内积，两边都给 $\tau_n(c^*a)\,2^{-r}\operatorname{Tr}(b)$，因此等式成立。这说明无限闭包的操作仍在每张有限矩阵上退回熟悉的归一化部分迹。由投影的嵌套，$E_nE_m=E_{\min(n,m)}$；下一章将用这些有限层的读数检查闭包有没有中心。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 在前两个因子上令 $e_{ij}$ 是 $M_2$ 的标准矩阵单位，计算 $E_1$ 在 $e_{01}\otimes e_{11}+e_{11}\otimes e_{10}+e_{00}\otimes I_2$ 上的值。再把各因子交换后算一次，说明期望的结果是否只取决于原算子的全迹。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 直接验证 $\|L_a\|=\|a\|=\|R_a\|$ 对局部矩阵 $a\in A_n$ 成立。提示：在同一矩阵层取秩一向量，并分别考虑 $a$ 和 $a^*$ 的最大奇异方向。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 证明对任意 $m,n$ 有 $E_mE_n=E_{\min(m,n)}$，并写出 $\|x\Omega\|_2^2$ 用 $E_n(x)$ 作的 Pythagoras 分解。何时 $\|E_n(x)\Omega\|_2=\|x\Omega\|_2$？

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 证明 $\mathcal R$ 上的正规迹态唯一。先检查任何迹态限制到 $A_n$ 时在各矩阵单位上的取值，再说明怎样把全部正规迹态的读数通过有限层极限。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 设 $b_j$ 在第 $j$ 个张量因子上为 $\operatorname{diag}(1,-1)$，其余为单位，令 $Z=\sum_{j\ge1}2^{-j}b_j$（算子范数收敛）。计算 $E_n(Z)$、$\|(Z-E_n(Z))\Omega\|_2$ 及 $\|Z-E_n(Z)\|$，比较后两种误差。

</div>
