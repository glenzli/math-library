# 第十章　秩一 Verma 模与奇异向量

第二章的有限维最高权链会停在最低权。现在先不让它停：给定任意复数 $\lambda$，把 $v,fv,f^2v,\ldots$ 都当作不同的向量，三条李括号还相容吗？如果相容，有限维模又从哪里来？本章把这两问化成系数 $j(\lambda-j+1)$ 的首次消失。

## 10.1　贯通整条降链的表示

沿用[第二章](02_highest_weights_and_polynomial_modules.md)的关系
$$
[h,e]=2e,\qquad [h,f]=-2f,\qquad [e,f]=h.
$$
在 $\mathbb C[x]$ 上写 $v_j=x^j$（$j\ge0$），定义
$$
f v_j=v_{j+1},\qquad h v_j=(\lambda-2j)v_j,\qquad
e v_0=0,\qquad e v_j=j(\lambda-j+1)v_{j-1}\quad(j\ge1).
\tag{10.1}
$$
前两条括号来自权的升降：$e$ 若不杀死 $v_j$ 就使权增加 $2$，$f$ 总使权减少 $2$。第三条在 $v_j$ 上的系数是
$$
(j+1)(\lambda-j)-j(\lambda-j+1)=\lambda-2j;
$$
当 $j=0$ 时第二项表示 $fev_0=0$。因此 (10.1) 定义一个 $\mathfrak{sl}_2(\mathbb C)$-模，记作 $M(\lambda)$，叫作**最高权 $\lambda$ 的 Verma 模**。等价的多项式作用是 $fp=xp$、$hp=\lambda p-2xp'$、$ep=\lambda p'-xp''$。这里是多项式空间，每个向量只含有限项；没有引入级数的收敛或任何拓扑。

**命题 10.1（普适性）。** 若 $V$ 是任意复 $\mathfrak{sl}_2$-模，则从 $M(\lambda)$ 到 $V$ 的模同态与满足 $hw=\lambda w,\ ew=0$ 的向量 $w\in V$ 一一对应。对应的同态把 $v_j$ 送到 $f^jw$；若 $w\ne0$，其像是 $w$ 生成的子模。

**证明。** 因为 $v_j=f^jv_0$，只需证明按此规则定义的线性映射与 $f,h,e$ 相容。$f$ 的相容性由定义得到；$[h,f]=-2f$ 归纳给出 $hf^jw=(\lambda-2j)f^jw$。对 $j\ge1$，用 $ef=fe+h$ 把 $ef^jw$ 改写为 $f(ef^{j-1}w)+hf^{j-1}w$：归纳系数为
$$
(j-1)(\lambda-j+2)+\lambda-2(j-1)=j(\lambda-j+1).
$$
$j=1$ 的首项为零。故 $e$ 也相容，即使某些 $f^jw$ 已等于零。反过来同态必须把 $v_0$ 送到满足这两式的向量。像包含 $w$ 并由 $f^jw$ 张成，又是子模，故正好是生成子模。

这也识别了[第五章 §5.3](05_highest_weight_classification_for_sl_n.md)的左理想商。在秩一令 $U=U(\mathfrak{sl}_2)$，$J_\lambda=Ue+U(h-\lambda 1)$。$1+J_\lambda$ 满足生成关系，于是普适性给出 $M(\lambda)\to U/J_\lambda$。反过来 $u+J_\lambda\mapsto u v_0$ 良定义。两种复合都固定各自的生成向量，所以互逆。这个证明也说明 $U/J_\lambda$ 在所有复参数下均非零且降链线性无关；没有为这一步调用一般 PBW 定理。

## 10.2　只有一个可能的非零真子模

在 $M(\lambda)$ 中称低于最高权、又被 $e$ 杀死的非零权向量为**奇异向量**。“低于”在这里精确指权为 $\lambda-2j$，其中 $j>0$。式 (10.1) 告诉我们：奇异向量存在当且仅当 $\lambda$ 是非负整数；若 $\lambda=m$，它们恰为 $v_{m+1}$ 的非零倍。

**定理 10.2（子模分类）。** 若 $\lambda\notin\mathbb Z_{\ge0}$，则 $M(\lambda)$ 不可约。若 $\lambda=m\in\mathbb Z_{\ge0}$，则唯一的非零真子模为
$$
T_{m+1}=\operatorname{span}\{v_j:j\ge m+1\}.
$$
它同构于 $M(-m-2)$；商模同构于第二章的 $(m+1)$ 维不可约模 $V_m$。

**证明。** 任何子模 $N$ 都含有其向量的各个权分量：对一个有限和 $\sum_{j\in A}a_j v_j$，在有限个互异的点 $\lambda-2j$ 上选插值多项式，在所需位置取 $1$，其余取 $0$，再代入 $h$。所以 $N$ 由它含有的 $v_j$ 张成。若 $N\ne0$，令 $j_0$ 为最小此类指标。$f$ 的稳定性迫使 $N$ 恰好是从 $j_0$ 起的尾链。若 $j_0=0$，它是全模；若 $j_0>0$，$e$ 的稳定性要求 $e v_{j_0}=0$，故 $\lambda=j_0-1$。反过来当 $j_0=m+1$ 时，$e$ 在尾链起点为零，其余三种升降都不离开尾链，所以确实得到子模。

$v_{m+1}$ 有权 $m-2(m+1)=-m-2$，故命题 10.1 给出 $M(-m-2)\to M(m)$。它把第 $j$ 个基向量送到 $v_{m+1+j}$，是到尾链的同构。商有基 $\bar v_0,\ldots,\bar v_m$；它们的升降公式和第二章 $V_m$ 的降链一致，包括 $f\bar v_m=0$，故商为 $V_m$。

于是有限维分类中的“链停止”更准确地说，是先出现一个还没有消失的最高向量，再把其生成的整个子模取商：
$$
0\longrightarrow M(-m-2)\longrightarrow M(m)
\longrightarrow V_m\longrightarrow0.
\tag{10.2}
$$
它不分裂。若有截面，$V_m$ 最高向量在 $M(m)$ 中的像只能是 $v_0$ 的非零倍，因为权 $m$ 只有一条线。但 $f^{m+1}$ 杀死前者而不杀死后者。特别地 $M(0)$ 的商虽是一维平凡模，$M(0)$ 本身却不是平凡模与 $M(-2)$ 的直和。

**例 10.3（同一个 Casimir 不等于同一个模）。** [命题 2.8](02_highest_weights_and_polynomial_modules.md)的交换计算只用了三条括号，并不需要有限维性。$\Omega=h^2+2h+4fe$ 在 $M(\lambda)$ 上的标量是 $\lambda(\lambda+2)$，因为这个标量在 $v_0$ 上成立，而 $\Omega$ 与 $f$ 交换。因此 $M(\lambda)$ 和 $M(-\lambda-2)$ 的 Casimir 标量相等。取 $\lambda=2$，$M(2)$ 有真子模、$M(-4)$ 没有；前者的权 $2$ 在后者甚至不存在。相等的标量在 (10.2) 两端连接出一个非平凡扩张，不给出同构。

## 10.3　用一张配对表找到退化

称复双线性形式 $B$ **反变**，如果 $h$ 的两侧作用可互换，且 $e$、$f$ 互为两侧的配对算子。这里具体要求 $B(hu,w)=B(u,hw)$、$B(fu,w)=B(u,ew)$、$B(eu,w)=B(u,fw)$。它不是 Hermitian 内积。

**命题 10.4（标准反变形式）。** 在 $M(\lambda)$ 上存在唯一满足 $B(v_0,v_0)=1$ 的反变双线性形式，且
$$
B(v_i,v_j)=0\ (i\ne j),\qquad
B(v_j,v_j)=j!\prod_{r=0}^{j-1}(\lambda-r).
\tag{10.3}
$$
空乘积为 $1$。若 $\lambda\notin\mathbb Z_{\ge0}$，形式无根基；若 $\lambda=m\in\mathbb Z_{\ge0}$，根基是 $T_{m+1}$。

**证明。** $h$ 的互换性给出 $(\lambda-2i)B(v_i,v_j)=(\lambda-2j)B(v_i,v_j)$，故非对角项为零。设 $D_j$ 为对角项，由 $f$、$e$ 的互换得
$$
D_{j+1}=B(fv_j,v_{j+1})=B(v_j,ev_{j+1})=(j+1)(\lambda-j)D_j.
$$
从 $D_0=1$ 唯一得到 (10.3)。反过来以此对角表定义 $B$，上述等式检查了 $f$ 与 $e$ 互换唯一可能非零的基向量配对；其余项为零。矩阵对称，所以交换两输入可检查另一条 $e$ 与 $f$ 互换；同权的 $h$ 互换也成立。一个向量在根基中恰当它只含对角值为零的项。对角值的首次消失与尾链的首次出现同为 $j=m+1$。

例如 $\lambda=2$ 的前四个对角值是 $1,2,4,0$；从 $v_3$ 开始的零值不是向量 $v_j$ 消失，而是它们无法被这个形式检测。形式下降到 $V_2$，在前三个基向量上仍然非退化。一般 Verma 模的普适性可参阅 [Pavel Etingof，MIT 18.757 第 8 讲](https://ocw.mit.edu/courses/18-757-representations-of-lie-groups-fall-2023/resources/mit18_757_f23_lec08_pdf/)；本章的无 PBW 秩一构造与退化计算都已经给出。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 对 $M(3)$ 列出 $e v_j$ 的系数及 $h v_j$ 的权（$1\le j\le6$），写出子模嵌入和有限维商的基。为什么第一次零系数之后的系数可以重新非零？

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 用命题 10.1 写出 $\operatorname{Hom}_{\mathfrak{sl}_2}(M(\mu),M(\lambda))$ 的维数判据。对 $\mu,\lambda\in\{0,-2,-1\}$ 列出所有非零格，并写出其中唯一的非对角映射的一个生成元。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 设 $a,b$ 是非负整数。计算从 $M(\lambda)$ 到 $V_a$ 及从 $V_b$ 到 $M(\lambda)$ 的同态空间维数。正向非零和反向非零是否互相推出？

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 对 $\lambda=2$ 和 $\lambda=\tfrac12$ 分别算 $B$ 在 $v_0,\ldots,v_4$ 上的对角值，比较整个形式的根基。为何 $\lambda=\tfrac12$ 的例子不能当成正定的实内积？

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 对整数权定义形式特征标，令权 $\nu$ 的一维贡献为 $t^\nu$，在 $\mathbb Z((t^{-1}))$ 中计算 (10.2) 三项的特征标。说明 $V_m\oplus M(-m-2)$ 与 $M(m)$ 虽然特征标相等，却不可能同构。

</div>
