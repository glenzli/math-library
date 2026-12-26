# 第一百三十七章　减少自由积怎样把自由独立的矩变成真正的态

前章说明自由独立的条件可以确定混合矩，但一个形式上的矩公式不自动给出正泛函。如果我们为每个代数预先选定一个态，怎样在一个共同的算子代数里同时实现它们，而且确实满足所有自由独立条件？本章从这些态各自的 GNS 空间出发，将每个空间的循环向量与其正交补分开，并把相邻指标不同的张量因子拼成一个 Hilbert 空间。不同代数通过修改张量最前面的因子来作用，由此构造减少自由积。我们进一步验证当原来的态都是迹时，自由积态也是迹且在这个具体构造的代数上忠实。整个构造从 Hilbert 空间表示出发，因此态的正性不会成为额外的待猜条件。

## 137.1　约化词 Hilbert 空间

设 $(A_i,\varphi_i)$（$i\in I$）为一族非零含幺 C* 代数及态，$I$ 为非空指标集合，允许不可数。对每个态取 GNS 表示 $(\pi_i,H_i,\Omega_i)$，其中 $\|\Omega_i\|=1$。记
$$
H_i^\circ=H_i\ominus\mathbb C\Omega_i.
$$
于是 $H_i=\mathbb C\Omega_i\oplus H_i^\circ$。又因为 $\Omega_i$ 循环，$H_i^\circ$ 是向量 $\pi_i(a^\circ)\Omega_i$ 的线性张成的范数闭包，其中 $a^\circ=a-\varphi_i(a)1$。

构造 Hilbert 空间
$$
\mathcal H=\mathbb C\Omega\ \oplus\
\bigoplus_{n\ge1}\ \bigoplus_{\substack{i_1,\ldots,i_n\in I\\ i_j\ne i_{j+1}}}
H_{i_1}^\circ\otimes\cdots\otimes H_{i_n}^\circ.
\tag{137.1}
$$
这里用 Hilbert 空间正交直和及 Hilbert 张量积，$\Omega$ 为独立选出的单位向量（真空向量）。不允许相邻标签相同，但非相邻标签可以重复。若某个 $H_i^\circ=0$，包含该因子的相应张量空间为零，构造仍然成立。

对固定 $i$，定义子空间 $\mathcal H(i)$ 为真空直和所有首标签不等于 $i$ 的约化张量空间的直和。由 (137.1) 可把全部空间拆成
$$
\mathcal H=\mathcal H(i)\oplus(H_i^\circ\otimes \mathcal H(i)),
$$
第二部分理解为将 $i$ 标签的向量接到每个不以 $i$ 开头的张量前面。

## 137.2　每个代数怎样在共同空间上作用

定义
$$
U_i:H_i\otimes\mathcal H(i)\longrightarrow\mathcal H
$$
为由以下公式延拓的幺正算子：
$$
U_i(\Omega_i\otimes\eta)=\eta,\qquad
U_i(h\otimes\eta)=h\otimes\eta\quad(h\in H_i^\circ),
$$
其中第二式右端按 (137.1) 理解为约化张量，若 $\eta=\Omega$ 则为长度一的 $h$。这确为幺正：$H_i=\mathbb C\Omega_i\oplus H_i^\circ$ 的两个部分分别被等距送到前面的正交直和两项，值域覆盖 $\mathcal H$。

令
$$
\lambda_i(a)=U_i(\pi_i(a)\otimes I_{\mathcal H(i)})U_i^*
\quad(a\in A_i).
$$
每个 $\lambda_i$ 是含幺星表示，且与 $\pi_i$ 有相同的核（$\mathcal H(i)$ 包含非零真空向量）。特别是若 $\varphi_i$ 忠实，则 $\pi_i$ 忠实，因为 $\pi_i(a)=0$ 给 $\varphi_i(a^*a)=0$，故 $\lambda_i$ 也忠实。

**命题 137.1（前置与消去公式）。** 对 $a\in A_i$ 及 $\eta\in\mathcal H(i)$，
$$
\lambda_i(a)\eta=\varphi_i(a)\eta+
(\pi_i(a^\circ)\Omega_i)\otimes\eta.
\tag{137.2}
$$
若 $h\in H_i^\circ$，则
$$
\lambda_i(a)(h\otimes\eta)=
\langle\Omega_i,\pi_i(a)h\rangle\,\eta
+h'\otimes\eta,
$$
其中 $h'=\pi_i(a)h-\langle\Omega_i,\pi_i(a)h\rangle\Omega_i\in H_i^\circ$。

**证明。** 第一式把 $\eta$ 用 $U_i^*$ 还原为 $\Omega_i\otimes\eta$，再用 $\pi_i(a)\Omega_i=\varphi_i(a)\Omega_i+\pi_i(a^\circ)\Omega_i$ 分解，最后应用 $U_i$。第二式同理，不过第一因子为 $h$，将 $\pi_i(a)h$ 分为沿 $\Omega_i$ 的分量与正交补，即得所给公式。证毕。

第一式在输入首标签不是 $i$ 时添加一个张量项；第二式在输入首标签已经为 $i$ 时，不会产生两个相邻相同的标签，而是把它们在 $H_i$ 中合并，并可能使前一个因子消失。这个结构与第 136 章词约化恰好相符。

## 137.3　减少自由积的存在性与正性

令
$$
\mathcal B=C^*\big(\{\lambda_i(A_i):i\in I\}\big)\subset B(\mathcal H),
\qquad
\varphi(b)=\langle\Omega,b\Omega\rangle.
$$
称 $(\mathcal B,\varphi)$ 为这些带态代数的减少自由积。它自动有一个良定义态，因为 $\varphi$ 是具体 Hilbert 空间中的单位向量态。

**定理 137.2（自由族的实现）。** 上述表示满足 $\varphi\circ\lambda_i=\varphi_i$，子代数 $\lambda_i(A_i)$ 关于 $\varphi$ 自由独立，且 $\Omega$ 为 $\mathcal B$ 的循环向量。

**证明。** 将 (137.2) 应用于真空 $\Omega$，其正交于所有非空约化张量，所以 $\langle\Omega,\lambda_i(a)\Omega\rangle=\varphi_i(a)$，给态限制。

取相邻指标不同的词 $\lambda_{i_1}(a_1)\cdots\lambda_{i_n}(a_n)$，假定各因素中心化，即 $\varphi_i(a_j)=0$（由态限制这与像中的中心化相同）。从右至左作用在 $\Omega$ 上，由 (137.2) 每一步都只有前置项，因为当前首标签与新加标签不同。因而
$$
\lambda_{i_1}(a_1)\cdots\lambda_{i_n}(a_n)\Omega
=\pi_{i_1}(a_1)\Omega_{i_1}\otimes\cdots\otimes\pi_{i_n}(a_n)\Omega_{i_n}.
$$
它位于长度 $n\ge1$ 的约化张量空间，与 $\Omega$ 正交，因此该词的期望为零，证明自由独立。

最后每个 $H_i^\circ$ 由中心化 GNS 向量稠密生成，其 Hilbert 张量积也由上述纯张量线性组合稠密生成。根据刚才的公式，这些向量均来自 $\mathcal B\Omega$；再加真空，式 (137.1) 证明 $\mathcal B\Omega$ 稠密。证毕。

当给定态并不忠实时，$\lambda_i$ 可能不是原代数的单射。例如原态杀掉一个非零直接和理想，其 GNS 表示可能将该理想映为零；减少自由积实际包含的是各 GNS 表示的像，而非强行将每个原代数作为忠实副本嵌入。若各态忠实，则确为真正的嵌入。

## 137.4　自由积的迹性质

**定理 137.3（迹和忠实性）。** 若每个 $\varphi_i$ 都是迹，则减少自由积态 $\varphi$ 为迹，且在 $\mathcal B$ 上忠实。它作为向量态限制于 $\mathcal B''$ 也为忠实正规迹。

**证明。** 首先验证对任意固定 $i$、$a\in\lambda_i(A_i)$，以及任意约化中心化词 $w=b_1\cdots b_n$，有 $\varphi(aw)=\varphi(wa)$。可以先令 $a$ 中心化，因为减去 $\varphi(a)1$ 不影响等式两边的差值。

若 $n=0$，两值相同。若 $n=1$，当 $a$ 与 $b_1$ 来自不同标签时，两值由自由性均为零；同一标签时，由该代数的原迹性质（以及态限制相等）得到等号。若 $n\ge2$，对于 $aw$，当 $a$ 的标签与首因子 $b_1$ 不同时，仍为约化中心化词，期望零。若相同，合并成 $ab_1=(ab_1)^\circ+\varphi(ab_1)1$：第一项和其余 $b_j$ 构成约化中心化词，第二项剩下长度 $n-1\ge1$ 的约化中心化词。二者期望皆零。$wa$ 同理从尾因子判断，期望亦零。因此等式对所有 $w$ 成立。

由命题 136.2，约化中心化词及单位线性张成代数生成的部分，故 $\varphi(ax)=\varphi(xa)$ 对任意生成代数元素 $x$ 成立；再用态连续性推广至 $\mathcal B$。任意有限乘积的生成元可逐次借上述关系循环移动，故 $\varphi(xy)=\varphi(yx)$ 对任意生成代数的 $x,y$ 成立，最后由范数稠密性得到全 $\mathcal B$ 的迹性质。

证明忠实性：若 $b\in\mathcal B$ 且 $\varphi(b^*b)=0$，则对任意 $c\in\mathcal B$，由迹关系及正序，
$$
\|bc\Omega\|^2=\varphi(c^*b^*bc)=\varphi(bcc^*b^*)
\le\|c\|^2\varphi(bb^*)=0.
$$
所以 $b$ 在稠密 $\mathcal B\Omega$ 上为零，得到 $b=0$。

最后向量态在 $\mathcal B''$ 上正规。迹关系可以先固定 $b\in\mathcal B$，使另一个因子由 $\mathcal B$ 强星有界逼近到任意 $x\in\mathcal B''$（Kaplansky 稠密）；利用向量态及固定乘法的强连续性，保留等式。再固定此 $x$，逼近第一个因子到任意 $y\in\mathcal B''$，所以全弱闭包仍为迹。$\Omega$ 对 $\mathcal B''$ 仍循环，上面用 $b,c$ 的同一迹不等式可直接应用于 $b,c\in\mathcal B''$，所以也忠实。证毕。

注意，本证明不要求各原始态忠实才推出弱闭包上的自由积态忠实；这是因为构造已经通过 GNS 表示消掉可能的零理想，并且在迹情形循环性足以证明忠实。若不假设原始态为迹，便不应自动沿用这段证明。

## 137.5　群代数给出的具体识别

设 $G_1,G_2$ 是离散群，$A_i=C_r^*(G_i)$ 采用左正则表示，迹 $\varphi_i(\lambda_g)=1$ 当 $g$ 为单位元、否则为零。其 GNS 空间可识别为 $\ell^2(G_i)$，真空是单位元坐标，中心化空间为非单位元坐标的闭线性张成。

由群自由积的约化词唯一性（这里使用标准群自由积的正规形定理），$\ell^2(G_1*G_2)$ 的基可识别为真空及
$$
g_1g_2\cdots g_n,\qquad
g_j\in G_{i_j}\setminus\{1\},\ i_j\ne i_{j+1}.
$$
这恰与 (137.1) 的张量基相符。$\lambda_i(\lambda_g)$ 的作用由前置、同组内乘法与可能的单位元消去组成，正是 $g$ 在自由积群上的左正则作用。因此上述 Hilbert 空间和表示的幺正识别给
$$
(C_r^*(G_1),\varphi_1)*(C_r^*(G_2),\varphi_2)
\cong C_r^*(G_1*G_2)
$$
（左侧为这里定义的减少自由积），而真空迹对应自由积群的单位元系数迹。例如 $G_1=G_2=\mathbb Z$ 时，其自由积为双生成自由群 $\mathbb F_2$；两个不同群的生成幺正元生成的子代数在这个迹下自由独立。该例具体体现了自由独立为什么要求约化词相邻标签交替。

## 习题

[查看本章题解](SOLUTIONS.md#第一百三十七章)

<div data-mb-exercise="ch137-ex01">

**练习 137.1（两项真空展开）。** 若 $a\in A_i,b\in A_j$ 且 $i\ne j$，写出 $\lambda_i(a)\lambda_j(b)\Omega$ 在真空、长度一和长度二各正交组成中的表达，核对其期望。

</div>

<div data-mb-exercise="ch137-ex02">

**练习 137.2（同标签合并）。** 对中心化 $a,b\in A_i$，求 $\lambda_i(a)\lambda_i(b)\Omega$ 的真空部分和长度一部分。说明为什么不会出现长度二且标签 $(i,i)$ 的约化张量。

</div>

<div data-mb-exercise="ch137-ex03">

**练习 137.3（非忠实态的一个零副本）。** 设 $A_1=\mathbb C\oplus\mathbb C$，$\varphi_1(a,b)=a$，$A_2$ 为任意带态代数。计算 $H_1,H_1^\circ$，证明第一代数在减少自由积中实际只贡献标量算子。

</div>

<div data-mb-exercise="ch137-ex04">

**练习 137.4（自由群的四个中心化因子）。** 在 $C_r^*(\mathbb F_2)$ 中记两个标准生成幺正元为 $u,v$，取单位元系数迹 $\varphi$。计算 $\varphi(u),\varphi(v),\varphi(uvu^*v^*)$ 与 $\varphi(uvv^*u^*)$，说明后一个词为何不能由自由交替条件判零。

</div>

<div data-mb-exercise="ch137-ex05">

**练习 137.5（忠实迹证明的关键）。** 在定理 137.3 中，若 $b\in\mathcal B$ 且 $\varphi(b^*b)=0$，逐步证明 $\|bc\Omega\|=0$ 对所有 $c\in\mathcal B$。说明若只是向量态而没有迹性质，上面哪一个步骤一般失效。

</div>
