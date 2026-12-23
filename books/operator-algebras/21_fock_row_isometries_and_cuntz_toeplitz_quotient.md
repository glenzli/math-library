# 第二十一章　把单边位移换成一棵词树，真空缺口留下什么商

[第十九章](19_toeplitz_extension_and_hardy_compression.md)在一条半线上设置位移，起点少掉的一维最终生出整个紧算子理想。若每个位置有 $d$ 个继承者，就可以同时沿 $d$ 个方向添字，像从一棵有根树向外走。每条路径上仍只有一个起点缺口，填平它却不会让不同的添字方向交换。本章精确说明词空间给出什么商，并验证这些关系并没有漏掉额外的范数约束。

## 21.1 在所有有限词上添一个字母

固定整数 $d\ge2$，字母集取 $\{1,\ldots,d\}$，$W_d$ 为有限词的集合，含空词 $\varnothing$。在 $\mathcal F_d=\ell^2(W_d)$ 的标准正交基上定义 $L_i e_w=e_{iw}$，其中 $iw$ 表示在左端添字母 $i$。则
$$
L_i^*L_j=\delta_{ij}I,\qquad
\sum_{i=1}^d L_iL_i^*=I-P_\varnothing,
$$
$P_\varnothing$ 是投影到空词的秩一算子。第一式由不同首字母张成正交值域得到；非空词有且只有一个首字母，故有第二式。对词 $\mu=\mu_1\cdots\mu_k$，约定 $L_\mu=L_{\mu_1}\cdots L_{\mu_k}$，空词对应单位。则 $L_\mu L_\nu^*$ 先试着移除前缀 $\nu$，再添前缀 $\mu$。比较两个前缀，$L_\nu^*L_\kappa$ 要么为零，要么等于未配上的剩余词算子或其伴随；这由逐个消去最前字母的 $L_i^*L_j$ 得出。故这些单项式的线性张成是含幺星代数，在 $\mathcal E_d=C^*(L_1,\ldots,L_d)$ 中稠密。

**命题 21.1（真空缺口与紧理想）。** 由 $P_\varnothing$ 在 $\mathcal E_d$ 内生成的闭双侧理想是全部紧算子 $\mathcal K(\mathcal F_d)$。商 $\mathcal O_d=\mathcal E_d/\mathcal K(\mathcal F_d)$ 非零，其像生成元 $S_i$ 满足
$$
S_i^*S_j=\delta_{ij}1,\qquad \sum_i S_iS_i^*=1 .
$$
后两式合称 Cuntz 关系。

**证明。** $L_\mu P_\varnothing L_\nu^*$ 将 $e_\nu$ 送到 $e_\mu$ 并杀掉其余基向量，给所有有限坐标的矩阵单位。其有限线性组合的范数闭包是紧算子：可以先按有限秩逼近紧算子，再将各秩一算子的两个向量截成有限坐标。反过来，紧算子在有界算子中构成理想，故由 $P_\varnothing$ 生成的理想不能更大。$\mathcal F_d$ 无限维而单位不紧，商非零。把两个词空间关系取商，得到 Cuntz 关系。关于这些等距生成元的原始研究，可对照 [Cuntz 的论文](https://doi.org/10.1007/BF01625776)。

## 21.2 其它一组等距算子哪些部分仍像词树

称 $V_1,\ldots,V_d$ 为非零 Hilbert 空间 $H$ 上的**行等距**，若 $V_i^*V_j=\delta_{ij}I$。各值域正交，让 $D=H\ominus\bigoplus_i V_iH$ 为一次添字所缺少的向量。对 $V_\mu$ 使用与 $L_\mu$ 相同的拼词习惯。

**定理 21.2（行等距的 Wold 分解）。** 有一个同时约化所有 $V_i$ 的正交分解
$$
H=H_{\mathrm s}\oplus H_{\mathrm c},\qquad
H_{\mathrm s}=\bigoplus_{\mu\in W_d}V_\mu D,\qquad
H_{\mathrm c}=\bigcap_{n\ge0}\bigoplus_{|\mu|=n}V_\mu H .
$$
这里“约化”指子空间同时对算子和伴随不变。词树一侧的各算子同构于 $L_i\otimes I_D$，另一侧满足 Cuntz 关系。纯词树一侧可以是零，也可以占满整个空间。

**证明。** 记 $R_n=\sum_{|\mu|=n}V_\mu V_\mu^*$、$R_0=I$。同长度的词有正交值域；在每个词后添一个字母只会缩小旧值域，所以 $R_{n+1}\le R_n$。并且
$$
R_n-R_{n+1}=\sum_{|\mu|=n}V_\mu P_D V_\mu^* .
$$
各层的差是正交投影；同层中的目标空间 $V_\mu D$ 也彼此正交。递减的正交投影强收敛到值域交集的投影：$n\le m$ 时 $\|(R_n-R_m)x\|^2=\|R_nx\|^2-\|R_mx\|^2$，故逐向量 Cauchy；强极限落在每个旧值域，且在交集上为恒等。这就给所写的正交和与交。

$V_i$ 作用在 $V_\mu D$ 上是加字母；$V_i^*$ 删匹配的首字母，不匹配则为零，在 $D$ 上也为零。故 $H_{\mathrm s}$ 约化各算子，映射 $e_\mu\otimes\xi\mapsto V_\mu\xi$ 为实现词树作用的酉映射。其正交补 $H_{\mathrm c}$ 也约化；因为 $H_{\mathrm c}\subset R_1H$，$R_1$ 在它上面为单位，故该侧满足 Cuntz 关系。这给出的是由原算子的值域确定的分解，不需要任意选一本基来指定两块。

## 21.3 为什么从词树的商得到的是全体 Cuntz 表示

**定理 21.3（径向压缩与泛性质）。** 对任何行等距 $V$，存在唯一含幺星同态 $\mathcal E_d\to C^*(V_1,\ldots,V_d)$ 把 $L_i$ 送到 $V_i$。若 $V$ 满足 Cuntz 关系，此映射唯一地通过商 $\mathcal O_d$，所以该商是 Cuntz 关系的泛 $C^*$-代数。

**证明。** 先假设 $V$ 满足 Cuntz 关系。对 $0<r<1$，定义
$$
J_r\xi=\sqrt{1-r^2}\sum_{\mu\in W_d}r^{|\mu|}e_\mu\otimes V_\mu^*\xi .
$$
由于 Cuntz 关系在每层迭代为 $\sum_{|\mu|=n}V_\mu V_\mu^*=I$，每层系数向量的平方和是 $\|\xi\|^2$；按几何级数加和知 $J_r$ 是等距，级数确实在张量积 Hilbert 空间中收敛。比较删去了首字母 $i$ 的项，得
$$
(L_i^*\otimes I)J_r=rJ_rV_i^* .
$$
由此逐字母递推并取伴随，得到
$$
J_r^*(L_\mu L_\nu^*\otimes I)J_r
 =r^{|\mu|+|\nu|}V_\mu V_\nu^*.
$$
对有限线性组合 $p=\sum_{\mu,\nu}a_{\mu,\nu}L_\mu L_\nu^*$，用等距压缩的范数不增，再令 $r\uparrow1$，得到
$$
\left\|\sum_{\mu,\nu}a_{\mu,\nu}V_\mu V_\nu^*\right\|\le\|p\|.
$$
因和是有限的，该极限在算子范数中成立。一般行等距按定理 21.2 分解，词树块上的组合是 $p\otimes I_D$，范数不超过 $\|p\|$；Cuntz 块用刚才的界。于是对任何行等距也有同一范数控制，特别是两种词线性组合若在 $\mathcal E_d$ 内相同，就在目标空间内相同。代入是星同态，因为乘积与伴随的前缀删除规则在两边一致；延拓到范数闭包给出唯一含幺星同态，像正是生成代数。若满足 Cuntz 关系，缺口 $P_\varnothing=I-\sum L_iL_i^*$ 映到零，整个紧理想也映到零，故通过商。追究抽象目标代数时可先选它的忠实 Hilbert 空间表示，结论再移回。

这一步并不意味着每组等距算子的任意压缩仍保持乘法：是径向系数取极限后才出现可靠的星同态。下一章将利用一个圆周作用，诊断何时由这条泛性质得到的商表示确实没有进一步核。

## 习题

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 对 $d=2$，计算 $L_{12}L_{21}^*$ 在 $e_{212},e_{2111},e_{122},e_\varnothing$ 上的像，再写出它与其伴随先后乘得的两个投影。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 若 $V_i=L_i\otimes I_{\mathbb C^m}$、$m\ge1$，求其缺口空间与 $\bigcap_n R_nH$。证明不同正整数 $m$ 的这些行等距不能由同一酉映射逐生成元共轭。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 在 $\ell^2(\mathbb Z_{\ge0})$ 上令 $V_i e_k=e_{dk+i-1}$，$1\le i\le d$。证明这是 Cuntz 族，算出 $R_n$ 和 Wold 分解。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 由词空间基直接证明每个 $L_i$ 的本质范数为一，而 $P_\varnothing$ 的本质范数为零。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 对满足 Cuntz 关系的 $V$，计算 $J_r^*(L_{12}L_2^*\otimes I)J_r$。再用 $L_1,L_1^*$ 查验 $A\mapsto J_r^*(A\otimes I)J_r$ 在 $0<r<1$ 时是不是乘法映射。

</div>

[本章习题解答](SOLUTIONS.md#第二十一章)
