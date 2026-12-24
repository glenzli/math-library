# 第三十二章　忘掉置换只留下降集，得到怎样的商与对偶

把长短相同的置换按下降位置归类，会损失很多次序信息，但保留下来的信息恰够约束一列非降下标：凡是下降的位置，下标必须严格往上走。这里有两个方向可以做同一件事。从置换走到拟对称函数，是把同类词合并；回到对偶时，是把反置换有同一份下降集的词加在一起。这一来一回，不能把「同一份」误写成「只含在某份里」。

## 32.1 下降集规定哪些相邻下标不能相等

对 $\rho\in S_n$，记 $\mathrm{Des}(\rho)=\{j\in[n-1]:\rho_j>\rho_{j+1}\}$。固定 $D\subseteq[n-1]$，令

$$
L_D^{(n)}=
\sum_{\substack{i_1\le\cdots\le i_n\\
                 i_j<i_{j+1}\ \text{若 }j\in D}}
x_{i_1}\cdots x_{i_n}.
$$

空词的函数为 $1$。这些是第十章拟对称函数的基本基。为看出它是基，把下标列切成最大相等段，设段之间的切口集合为 $T$；每个 $T$ 对应一份合成 $\alpha(T)$。于是

$$
L_D^{(n)}=\sum_{T\supseteq D}M_{\alpha(T)}.
$$

包含关系给出首系数为一的三角变换，反演后 $L_D^{(n)}$ 全部线性独立且张成这一阶。注意 $D$ 中的严格比较一定是实际切口，但不在 $D$ 的位置也允许下标严格增加。

## 32.2 一种稳定的合并规则证明下降映射保乘法

沿用[第三十一章](31_permutation_hopf_algebra_shifted_shuffle_and_self_duality.md)的 $\mathcal P$。定义线性映射

$$
\pi(\mathbf F_\rho)=L_{\mathrm{Des}(\rho)}^{(n)}.
$$

**定理 32.1（下降商）。** $\pi:\mathcal P\to\operatorname{QSym}_k$ 是满的分次 Hopf 映射。其核在每一阶由具有同一下降集的两个置换基元之差张成。

**证明。** 对一个互异字母的词，给每个位置配一个正整数下标，并要求沿原词非降、在下降位置严格增加。这等价于沿词读出的二元组「下标、字母」按字典序严格递增：下标相等时，必须靠字母增大来打破平局。计算两个 $L$ 的乘积时，分别给 $\sigma$ 和 $\tau[p]$ 合法地配下标（整体加偏移量不改变后者的下降集）。将全部二元组按这样的字典序排序，得到唯一全词；它保留两个原词各自的顺序，因此是移位洗牌，而合并后的下标序列仍满足全词的下降约束。反过来，给一个移位洗牌词的合法下标列，抽出两个来源的子序列，就复原原先的配法。由此逐单项式得到乘法相容。

余乘由有序字母表 $X<Y$ 的代入定义。一个合法的下标列必先使用 $X$ 再使用 $Y$，某处切口两侧分别来自这两个表；跨切口的比较必严格成立，即使该位置在原下降集中也无额外障碍。切口左、右各自保留原词在该段内的比较，恰是标准化前缀与后缀的下降集。将所有切口相加，正得到 $(\pi\otimes\pi)\Delta(\mathbf F_\rho)$。单位、余单位由空词及正次分量的约定相容，反极则由卷积逆的唯一性相容。

给定 $D$，在不属于 $D$ 的位置断开置换词，在每一段内将连续整数倒序排，各段依次配给比前一段全部更大的整数。段内恰在 $D$ 中产生下降，段界只产生上升，故所有 $D$ 均可实现，映射满射。对固定次数，核内各同类基元的系数和必须为零，因为其像是独立的基；按类取一个代表，将其余元素减去该代表，就给出所述差的张成。

## 32.3 对偶为什么要在逆置换上看下降

由[第十章](10_quasisymmetric_functions_and_their_graded_dual.md)，$\mathbf H_\alpha$ 是 $\operatorname{NSym}_k$ 中对偶于 $M_\alpha$ 的基。记 $D_\alpha$ 为合成 $\alpha$ 的真前缀和集合。定义

$$
\mathbf R_\alpha=
\sum_{D_\beta\subseteq D_\alpha}
(-1)^{|D_\alpha|-|D_\beta|}\mathbf H_\beta.
$$

它与 $L_D^{(n)}$ 配对时，只有 $D\subseteq D_\beta\subseteq D_\alpha$ 的项贡献。按是否取某个未强制的切口配对消去，得到配对为一当且仅当 $D=D_\alpha$，否则为零。于是这份带符号的和给出基本基的对偶（带状基）。

对下降商取分次对偶，再用第三十一章的自对偶配对识别 $\mathcal P^*$ 与 $\mathcal P$，得到一个 Hopf 嵌入 $\iota:\operatorname{NSym}_k\hookrightarrow\mathcal P$，其两套基的像为

$$
\iota(\mathbf H_\alpha)=
\sum_{\rho:\,\mathrm{Des}(\rho^{-1})\subseteq D_\alpha}\mathbf F_\rho,
\qquad
\iota(\mathbf R_\alpha)=
\sum_{\rho:\,\mathrm{Des}(\rho^{-1})=D_\alpha}\mathbf F_\rho.
$$

理由是 $\iota(z)$ 与 $\mathbf F_\sigma$ 配对时，等于 $z$ 与 $L_{\mathrm{Des}(\sigma)}^{(n)}$ 的配对。在自对偶约定下，要读取 $\iota(z)$ 的 $\mathbf F_\rho$ 系数，应把 $\sigma$ 取为 $\rho^{-1}$。对 $\mathbf H_\alpha$，只能检查 $D_\alpha$ 是否包含给定下降集；对 $\mathbf R_\alpha$，则要求完全相等。取分次对偶在每一阶都是有限维的，所以满射确实转成单射，而不是只给出形式上的包含。

## 练习

<div data-mb-exercise="ch32-ex01">

用 $\mathbf F_{21}\mathbf F_1$ 的移位洗牌，计算 $L_{\{1\}}^{(2)}L_{\varnothing}^{(1)}$。列出每个结果对应哪一个三字置换的下降集。

</div>

<div data-mb-exercise="ch32-ex02">

由两套有序字母表代入，求 $\Delta L_{\{2\}}^{(3)}$。再对 $\mathbf F_{231}$ 先求余乘、后做下降映射，核对二者。

</div>

<div data-mb-exercise="ch32-ex03">

对 $n=6$ 与 $D=\{1,2,4\}$，按分段法写出一份下降集恰为 $D$ 的置换。并验证 $L_{\{1\}}^{(3)}$ 在单项式基中的展开。

</div>

<div data-mb-exercise="ch32-ex04">

找出 $\pi$ 在三次分量的核的一组基，计算其中至少一条基差的余乘，判断它是否本原。为什么核的维数不会超过两维？

</div>

<div data-mb-exercise="ch32-ex05">

取合成 $\alpha=(2,1)$，分别写出 $\iota(\mathbf H_\alpha)$ 与 $\iota(\mathbf R_\alpha)$。明确区分 $\rho$ 的下降集和 $\rho^{-1}$ 的下降集。

</div>
