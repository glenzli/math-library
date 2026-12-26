# 第五十三章　弱闭理想为什么一定切出一个中心分量

矩阵里的一个角可以只取到一个坐标子空间，但它通常不对整个矩阵代数的左右乘法稳定。如果要求理想还对弱算子极限封闭，任意一组被保留的向量方向就必须合并成一个中心投影。本章先确定一个投影实际占用了哪些中心分量，再用这个概念区分弱闭理想与弱闭遗传子代数。

## 53.1　用中心支撑判断两个角能否相乘

设 $M\subseteq\mathcal B(H)$ 是 von Neumann 代数，记 $Z(M)=M\cap M'$ 为中心。对投影 $p\in M$，由[第五十二章](52_projection_lattices_supports_and_polar_decomposition.md)的投影格可问：哪个最小的中心投影盖住 $p$？

**命题 53.1（中心支撑）。** 令
$$
K_p=\overline{\operatorname{span}}\{a p\xi:a\in M,\ \xi\in H\}.
$$
到 $K_p$ 的投影 $z(p)$ 是满足 $p\le z$ 的最小中心投影，称为 $p$ 的中心支撑。并且
$$
z(p)=\bigvee_{u\in\mathcal U(M)}u p u^*,\qquad
pMq=\{0\}\Longleftrightarrow z(p)z(q)=0
\tag{53.1}
$$
对任意投影 $p,q$ 成立，其中 $\mathcal U(M)$ 是 $M$ 的酉元集合。

**证明。** $K_p$ 被 $M$ 及其伴随保持，因为将左边的 $a$ 乘以任何 $b\in M$ 仍属于 $M$。也被 $M'$ 及其伴随保持，因为对 $b\in M'$ 有 $b a p\xi=a p b\xi$。因此 $P_{K_p}$ 在 $M'$ 和 $M''=M$ 中，是中心投影。$pH\subseteq K_p$ 来自可取 $a=I$；若中心投影 $z$ 满足 $p\le z$，则 $(I-z)ap=a(I-z)p=0$，故 $K_p\subseteq zH$，得到最小性。

对 (53.1) 的第一式，所有 $u p u^*$ 都不超过 $z(p)$，因为 $z(p)$ 与 $u$ 交换。反过来令 $q_0$ 为它们的上确界，任给酉元 $v$，共轭 $a\mapsto vav^*$ 保持投影序并置换这一族，所以 $vq_0v^*=q_0$。和所有酉元交换意味着和 $M$ 交换：每个自伴收缩 $a$ 是酉元 $a+i(I-a^2)^{1/2}$ 及其伴随的半和，而一般元素由两个自伴元线性组合得到。故 $q_0$ 中心且 $q_0\ge p$，由最小性反得 $z(p)\le q_0$。

若 $pMq=\{0\}$，则 $p$ 杀掉 $K_q$，因此 $p\,z(q)=0$，即 $p\le I-z(q)$。这个上界中心，所以 $z(p)\le I-z(q)$，得 $z(p)z(q)=0$。反向利用中心性：$p a q=p z(p)a z(q)q=0$ 对所有 $a$ 成立。

## 53.2　闭理想就是中心角

[第十四章](14_trace_class_predual_and_ultraweak_continuity.md)中，超弱拓扑由迹类泛函给出；在那里已经验证，共同范数有界的强算子收敛推出超弱收敛。本章同时讨论弱算子闭和超弱闭，不预先要求这两种闭性对任意集合等价。

**定理 53.2（弱闭双侧理想的分类）。** 闭双侧线性理想 $\mathcal J\subseteq M$ 若在弱算子拓扑或超弱拓扑中任一种闭，则必唯一写成
$$
\mathcal J=zM=Mz=zMz
\tag{53.2}
$$
其中 $z\in Z(M)$ 为投影。反过来，每个这样的 $zM$ 在两种拓扑中都闭。商映射可等距星同构地写为 $a\mapsto(I-z)a$，以 $(I-z)M$ 为商代数。

**证明。** 这两种闭性都蕴含范数闭性，故由[第三十八章](38_approximate_identities_and_closed_ideals.md)，$\mathcal J$ 是星理想，具有正收缩逼近单位 $(e_\alpha)_\alpha$。在 $H$ 上看 $\mathcal J$ 的包含表示，由命题 38.4，$e_\alpha$ 强收敛到 $L=\overline{\operatorname{span}}\mathcal JH$ 上的正交投影 $z$。这个网由正收缩组成，所以同时弱算子和超弱收敛；任取一条给定的闭性，都得到 $z\in\mathcal J$。由左理想性质，$L$ 被 $M$ 及其伴随保持，所以 $z\in M'$，因而中心。对 $a\in\mathcal J$，$aH\subseteq L$ 给 $za=a$；反过来，$z\in\mathcal J$ 且 $\mathcal J$ 是右理想，给 $zM\subseteq\mathcal J$。故 (53.2) 成立。若 $z'M=\mathcal J$，则 $z'\in\mathcal J$ 故 $zz'=z'$，也有 $z'z=z$，所以 $z=z'$。

对任何中心投影 $z$，$zM=\{a\in M:(I-z)a=0\}$。固定算子的左乘在弱算子拓扑中连续，因为只把测试向量换成另一个固定向量；在超弱拓扑中也连续，因为对每个迹类 $s$，$\operatorname{Tr}(s(I-z)a)$ 仍由迹类 $s(I-z)$ 测试。因此这两个核都闭。最后，$a\mapsto(I-z)a$ 由中心性为星同态，满射到 $(I-z)M$，且核为 $zM$。商为 $C^*$ 代数，诱导的单射星同态等距，所以它就是所求商。$\mathcal J=0$ 时 $z=0$，$\mathcal J=M$ 时 $z=I$。

特别地，若星同态 $\pi:M\to N$ 在超弱拓扑下连续（称为正规星同态），则 $\ker\pi$ 是超弱闭理想，可以先抛掉一个中心角 $zM$，余下的限制在 $(I-z)M$ 上为单射。因此在非零因子（即 $Z(M)=\mathbb CI$）上，非零正规星表示没有非零核。

## 53.3　弱闭遗传子代数不要求中心投影

**命题 53.3（弱闭遗传子代数的形状）。** 设 $\mathcal D\subseteq M$ 是[第三十九章](39_hereditary_subalgebras_and_positive_compression.md)意义下的遗传子代数。若它弱算子闭或超弱闭，则存在唯一投影 $p\in M$ 使 $\mathcal D=pMp$。反过来，对任意投影 $p$，$pMp$ 都是两种意义下闭的遗传子代数。它为 $M$ 的双侧理想，当且仅当 $p$ 中心。

**证明。** 取 $\mathcal D$ 的正收缩逼近单位，由包含表示和命题 38.4 取强极限 $p$，就是到 $\overline{\operatorname{span}}\mathcal DH$ 的投影。网一致有界，因此所给闭性让 $p\in\mathcal D$。对 $d\in\mathcal D$，因 $d$ 及 $d^*$ 的像都在该闭包中，$pd=dp=d$，所以 $\mathcal D\subseteq pMp$。反过来，$p\in\mathcal D$ 及遗传夹乘判据推出 $pMp\subseteq\mathcal D$。一个角的单位就是 $p$，所以它唯一；零角对应零投影。

对任意 $p$，由夹乘判据知 $pMp$ 遗传，且 $pMp=\{a\in M:pap=a\}$。固定算子在左右相乘在两种拓扑中连续（超弱连续性由迹类与有界算子的乘法仍为迹类），故这个等式的解集闭。若 $p$ 中心，$pMp=pM$ 是理想；反过来，若是理想，定理 53.2 给一个中心投影作为它的单位，由单位的唯一性它就是 $p$。

## 习题

[查看本章题解](SOLUTIONS.md#第五十三章)

<div data-mb-exercise="ch53-ex01">

**练习 53.1（正交的投影未必位于不同中心块）。** 在 $M=M_2(\mathbb C)\oplus M_3(\mathbb C)$ 中取 $p=E_{11}\oplus0$、$r=E_{22}\oplus0$ 和 $q=0\oplus E_{11}$。求三个投影的中心支撑。虽然 $pr=0$，请给出一个 $pMr$ 中的非零元，并证明 $pMq=0$。

</div>

<div data-mb-exercise="ch53-ex02">

**练习 53.2（紧算子理想的两种闭包）。** 对无限维 $H$，证明 $\mathcal K(H)$ 在范数下是闭真理想，而在 $\mathcal B(H)$ 中的弱算子闭包与超弱闭包都是 $\mathcal B(H)$。提示：对每个 $T$，用有限维投影从两侧压缩。

</div>

<div data-mb-exercise="ch53-ex03">

**练习 53.3（无限个矩阵块中的超弱闭理想）。** 将 $M=\prod_{j\in J}M_{n_j}(\mathbb C)$ 有界直积按坐标作用在 $\bigoplus_{j\in J}\mathbb C^{n_j}$ 上，设 $J$ 非空、$n_j\ge1$。刻画它所有超弱闭双侧理想，写出相应的商。说明此结论并不是说所有范数闭理想都具有相同形状。

</div>

<div data-mb-exercise="ch53-ex04">

**练习 53.4（弱闭角不是弱闭理想）。** 在 $\mathcal B(H)$ 中取一个非零真投影 $p$。用一个秩一算子证明 $p\mathcal B(H)p$ 不是双侧理想，但它是弱算子和超弱闭的遗传子代数。求这个角生成的最小弱算子闭双侧理想。

</div>

<div data-mb-exercise="ch53-ex05">

**练习 53.5（正规表示在因子上不能抛掉非零理想）。** 证明 $\mathcal B(H)$ 的中心只有标量算子。对任意非零 Hilbert 空间 $K$，证明每个含幺正规星同态 $\pi:\mathcal B(H)\to\mathcal B(K)$ 都忠实。再说明当 $H$ 无限维时，模紧算子的商映射复合一个忠实含幺表示为何不能是正规星同态。

</div>
