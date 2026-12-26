# 第八十七章　多个端同态怎样共同扭转字空间及其核代数

若只有一个自同构，去掉单边移位的缺陷会产生可逆的整数群行动。多个端同态却可以由几个不同方向的产生元来实现，每增加一个字母，基础代数系数就由该字母指定的端同态重新解释。即使这些端同态彼此不交换，对应模的平衡关系仍然可以确定系数的确切次序。本章构造这一自由有限列的扭转对应模，并把其不动点核代数写成明确的矩阵代数递增系统，从而看到不同动力作用如何体现在层间嵌入中。

## 87.1　带不同端同态的自由右列模

设 $\mathcal A$ 为非零含幺 $C^*$ 代数，$r\ge1$，给定含幺单射星端同态 $\alpha_1,\ldots,\alpha_r:\mathcal A\to\mathcal A$，不要求满射或相互交换。令 $E=\mathcal A^r$ 为标准右列模，左作用改为
$$
\varphi(a)(x_1,\ldots,x_r)
=(\alpha_1(a)x_1,\ldots,\alpha_r(a)x_r).
$$
由逐坐标矩阵作用，这确实为忠实含幺星同态；其标准列 $(e_i)$ 为有限 Parseval 框架，因此第八十三章的普遍协变代数和规范唯一性结论适用。

**定理 87.1（行等距元的扭转协变）。** $\mathcal O(E)$ 由含幺基础表示 $\pi$ 和 $r$ 个等距元 $S_1,\ldots,S_r$ 生成，具有普遍关系
$$
S_i^*S_j=\delta_{ij}1,\qquad
\sum_{i=1}^r S_iS_i^*=1,\qquad
\pi(a)S_i=S_i\pi(\alpha_i(a)).
$$

**证明。** 在普遍协变表示中取 $S_i=t(e_i)$，内积关系及有限标准框架协变给前两式。因 $\varphi(a)e_i=e_i\alpha_i(a)$， 左右作用关系给第三式。任意 $x=\sum_i e_i x_i$，所以 $t(x)=\sum_i S_i\pi(x_i)$，这些生成元已覆盖全部对应模。

反过来，若含幺星同态 $\pi$ 与这些 $S_i$ 满足三条等式，定义 $t(x)=\sum_i S_i\pi(x_i)$。于是
$$
t(x)^*t(y)=\sum_{i,j}\pi(x_i)^*S_i^*S_j\pi(y_j)
=\pi\left(\sum_i x_i^*y_i\right)=\pi(\langle x,y\rangle).
$$
右作用直接由乘法保持，左作用由第三式得到 $\pi(a)t(x)=\sum_i S_i\pi(\alpha_i(a)x_i)=t(\varphi(a)x)$。标准列上的框架协变正好是第二式。由普遍性质知这给出 $\mathcal O(E)$ 的表示，且表示生成的代数由相同生成元决定。两份生成关系因而等价。

这说明所有 $S_i$ 的值域正交，却不意味着这些等距元彼此交换，也不意味着 $\alpha_i$ 交换。这些关系只规定基础代数经过一个特定字母时的变换。

## 87.2　字中系数的次序

对长度 $n$ 的字 $\mu=(i_1,\ldots,i_n)$，令 $e_\mu=e_{i_1}\otimes\cdots\otimes e_{i_n}$，$S_\mu=S_{i_1}\cdots S_{i_n}$，定义
$$
\alpha_\mu=\alpha_{i_n}\circ\cdots\circ\alpha_{i_1}.
$$
空字对应 $e_\varnothing=1_{\mathcal A}$、$S_\varnothing=1$、$\alpha_\varnothing=\operatorname{id}$。

**命题 87.2（迭代左作用的逆序复合）。** 在第 $n$ 次张量层，$(e_\mu)_{|\mu|=n}$ 为正交有限 Parseval 框架，且
$$
\varphi_n(a)e_\mu=e_\mu\alpha_\mu(a),\qquad
\pi(a)S_\mu=S_\mu\pi(\alpha_\mu(a)).
$$

**证明。** 由命题 79.1 的内积公式，先比较两个首字母。它们相异时内积为零，相同时产生单位代数元素，再比较下一因子，因此等长标准字内积为 $\delta_{\mu\nu}1$。命题 82.2 的张量框架结论说明这些字生成整个张量层。左作用先在首字母上给 $e_{i_1}\alpha_{i_1}(a)$；把右代数元素移到第二因子使用平衡关系，再给 $\alpha_{i_2}(\alpha_{i_1}(a))$。逐次移动直至最后即得到所述复合次序。第二式亦可直接由定理 87.1 逐字移动 $\pi(a)$ 得到，同样必须按这个次序复合。

这里例如 $\pi(a)S_iS_j=S_iS_j\pi(\alpha_j(\alpha_i(a)))$，绝不能在未假设交换性的情况下把内外两个 $\alpha$ 调换。

## 87.3　核代数中的层间矩阵嵌入

由上一节框架，$E^{\otimes n}\cong\mathcal A^{r^n}$，所以 $K_n=\mathcal K(E^{\otimes n})\cong M_{r^n}(\mathcal A)$。在基础代数 $\mathcal A$ 和核代数阶段均使用第八十二章的嵌入。为了与给定的端同态联系，令 $B=(b_{\mu\nu})$ 表示第 $n$ 层模算子，使
$$
Be_\nu=\sum_{|\mu|=n}e_\mu b_{\mu\nu}.
$$

**定理 87.3（扭转的块矩阵嵌入）。** $B\mapsto B\otimes1_E$ 的第 $n+1$ 层矩阵满足
$$
(B\otimes1_E)_{(\mu,i),(\nu,j)}=\delta_{ij}\alpha_j(b_{\mu\nu}).
$$
若按最后一个字母对标准列重新排列，它就是
$$
B\longmapsto \operatorname{diag}(\alpha_1^{(r^n)}(B),\ldots,\alpha_r^{(r^n)}(B)),
$$
其中上标表示逐元素放大。$\mathcal O(E)$ 的规范作用固定点代数就是此递增系统的范数极限。

**证明。** 对第 $n+1$ 层的标准字，
$$
(B\otimes1_E)(e_\nu\otimes e_j)
=\sum_\mu e_\mu b_{\mu\nu}\otimes e_j
=\sum_\mu e_\mu\otimes e_j\alpha_j(b_{\mu\nu}),
$$
第二式用平衡关系与左作用定义。故矩阵元素如所写。按末字母重排坐标得到块对角公式，每个块都是端同态逐元素作用，因此与对应模抽象张量嵌入一致。每个 $\alpha_j$ 忠实使这份星同态等距单射（也可应用命题 82.1）。

第八十二章与推论 83.4 已知规范作用的固定点代数为 $K_n$ 通过 $B\mapsto B\otimes1_E$ 的递增极限，故代入刚证明的嵌入公式即可。具体地，每个阶段在生成代数中由同次单项式 $S_\mu\pi(b_{\mu\nu})S_\nu^*$ 线性张成（取矩阵单位的秩一作用）。兼容性也可直接由 $\sum_j S_jS_j^*=1$ 和 $\pi(b)S_j=S_j\pi(\alpha_j(b))$ 检查：
$$
S_\mu\pi(b)S_\nu^*
=\sum_j S_{\mu j}\pi(\alpha_j(b))S_{\nu j}^*.
$$

若所有 $\alpha_j=\operatorname{id}$，嵌入变为 $B$ 的 $r$ 次对角重复。记 $UHF_r$ 为 $M_{r^n}(\mathbb C)$ 通过同样重复嵌入的范数极限（$r=1$ 时为 $\mathbb C$）。这时固定点代数同构于 $\mathcal A\otimes_{\min}UHF_r$：有限阶段由矩阵放大同构 $\mathcal A\otimes_{\min}M_{r^n}(\mathbb C)\cong M_{r^n}(\mathcal A)$，并保持相应嵌入；这些张量有限阶段的并在最小张量积中稠密，因为任意有限和的第二因子均可范数逼近至有限阶段，而且纯张量有范数乘积界。两边完成因此给出同构。

## 87.4　普通交换系数与非交换动力的对比

所有 $\alpha_j$ 恒等时，$\pi(\mathcal A)$ 与各 $S_i$ 以及它们的伴随都交换。因此由最大张量积的普遍性质与定理 87.1，
$$
\mathcal O(E)\cong\mathcal A\otimes_{\max}\mathcal O_r,
$$
其中 $\mathcal O_r$ 为 $r$ 个等距元、值域正交且值域投影和为单位的普遍代数，$r=1$ 表示一个普遍酉元的代数 $C(\mathbb T)$。确实任一满足定理 87.1 的表示同样给出互相交换的 $\mathcal A$ 表示与 $\mathcal O_r$ 表示，反过来也成立，两套普遍性质的同态在生成元上互逆。这个论证不需要先证明 $\mathcal O_r$ 核性；所以使用最大张量积而不擅自替换成最小张量积。

非恒等且不交换的端同态则可以导致完全不同的字权重。例如 $\mathcal A=C(\mathbb T)$，令 $\alpha_1(a)(z)=a(e^{i\theta}z)$、$\alpha_2(a)(z)=a(z^2)$，取 $\theta$ 不为 $2\pi$ 的整数倍。两个都是含幺单射星同态，但对坐标函数 $u$，
$$
(\alpha_2\circ\alpha_1)(u)=e^{i\theta}u^2,\qquad
(\alpha_1\circ\alpha_2)(u)=e^{2i\theta}u^2.
$$
它们不相等。因此字 $S_1S_2$ 与 $S_2S_1$ 在左系数穿过后的行为不同；不能仅用每个字母出现几次来计算作用。核代数的块嵌入也记录了这些端同态，而不仅记录字的长度。

## 习题

[查看本章题解](SOLUTIONS.md#第八十七章)

<div data-mb-exercise="ch87-ex01">

**练习 87.1（非交换字的系数次序）。** 设 $r=2$。将 $\pi(a)S_2S_1S_2$ 的基础代数系数移到最右侧，写出其准确复合次序。对 87.4 节示例的坐标函数 $u$ 给出具体结果。

</div>

<div data-mb-exercise="ch87-ex02">

**练习 87.2（矩阵单项的层间传播）。** 设 $r=2$，第1层矩阵 $B=E_{12}(b)$。按末字母重新排列第2层坐标，写出 $B\otimes1_E$ 的两个 $2\times2$ 对角块；再用代数中的同次词嵌入公式核对。

</div>

<div data-mb-exercise="ch87-ex03">

**练习 87.3（恒等端同态的核）。** 所有 $\alpha_i$ 恒等、$\mathcal A=M_d(\mathbb C)$ 时，描述各阶段 $K_n$ 的大小以及层间嵌入，说明为何其核为有限维矩阵代数的递增极限。

</div>

<div data-mb-exercise="ch87-ex04">

**练习 87.4（不等长字的前缀消去）。** 对任意字 $\mu,\nu$，计算 $S_\mu^*S_\nu$：分别考虑 $\nu$ 以 $\mu$ 为前缀、$\mu$ 以 $\nu$ 为前缀及两字均不为另一字的前缀。

</div>

<div data-mb-exercise="ch87-ex05">

**练习 87.5（规范平均仍与端同态无关）。** 给任意三个字母编成的字 $\mu$、两个字母编成的字 $\nu$ 以及 $a\in\mathcal A$，求规范平均对 $S_\mu\pi(a)S_\nu^*$ 的作用；再对等长的两字求平均。说明为何端同态的具体复合不改变这个结果。

</div>
