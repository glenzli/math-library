# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 由命题 1.4，每个元素的平方仍为 $1/n$，故 $m_2(A_n)=1$。但现在 $\operatorname{Tr}(A_n)=\sqrt n\,\xi$，所以 $\mathbb E[(\operatorname{Tr}A_n)^2]=n$。与例题 1.11 的计算一样，全一向量是特征值 $\sqrt n\,\xi$ 的特征向量，而坐标和为零的子空间被送到零。因此 $m_4(A_n)=n$，期望也是 $n$。与命题 1.6、1.10 相比，二阶谱矩没有改变；当 $n\ge2$ 时，迹的平方期望和第四谱矩期望都改变了。

取闭路 $1,1,2,2,1$。两个自环各出现一次，连接 $1,2$ 的边出现两次。在本题中，四步的符号乘积却是 $\xi^4=1$。这不违反命题 1.9，因为这里不同边的符号不独立。$n=1$ 时只有一个符号，两个模型相同。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 由命题 1.4，非对角的 $n(n-1)$ 个元素各贡献 $1/n$，对角元不贡献。因此 $m_2(\widetilde W_n)=(n-1)/n$。

按命题 1.9 的证明展开迹。任何含自环的项都直接等于零；对无自环的项，非对角符号仍按不同边独立，故仍用同一个偶数条件筛选。查看命题 1.10 的分类：三个顶点的两种形状都没有自环，共 $2n(n-1)(n-2)$ 条；两个顶点时只能跨越四次，共 $2\binom n2=n(n-1)$ 条；一个顶点时没有无自环的闭路。因此
$$
\mathbb E[m_4(\widetilde W_n)]
=\frac{2n(n-1)(n-2)+n(n-1)}{n^3}
=\frac{(n-1)(2n-3)}{n^2}.
$$
$n=1$ 时矩阵为零，两个谱矩都为零。$n=2$ 时，$\widetilde W_2^2=I_2/2$，由命题 1.4 直接得到 $m_2=1/2$、$m_4=1/4$，与公式一致。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 由对称性，$(W_n^2)_{ii}=\frac1n\sum_k\varepsilon_{ik}^2=1$。对 $i\ne j$，写
$$
(W_n^2)_{ij}=\frac1n\sum_{k=1}^n X_k,
\qquad X_k=\varepsilon_{ik}\varepsilon_{kj}.
$$
每个 $X_k^2$ 都等于 $1$。若 $k\ne\ell$ 且 $\{k,\ell\}=\{i,j\}$，则 $X_kX_\ell=\varepsilon_{ii}\varepsilon_{jj}$，期望为零。否则交换 $k,\ell$ 的名字后可设 $k\notin\{i,j\}$。此时 $\varepsilon_{ik}$ 和 $\varepsilon_{kj}$ 对应不同的边，而 $X_\ell$ 的两条边都不含顶点 $k$。所以 $\varepsilon_{ik}$ 在整个乘积里只出现一次，且独立于其余符号，交叉期望仍为零。由此
$$
\mathbb E[((W_n^2)_{ij})^2]=\frac1{n^2}\sum_{k=1}^n\mathbb E[X_k^2]=\frac1n.
$$
用命题 1.4 将 $m_4(W_n)$ 写成 $\operatorname{Tr}((W_n^2)^2)/n$。因 $W_n^2$ 也是实对称矩阵，这就是它的所有元素的平方之和再除以 $n$。故
$$
\mathbb E[m_4(W_n)]
=\frac1n\left(n+n(n-1)\frac1n\right)=2-\frac1n.
$$

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 取 $A$ 的对角元为十个 $0$、五个 $\sqrt2$ 和五个 $-\sqrt2$；取 $B$ 的对角元为八个 $1/\sqrt2$、八个 $-1/\sqrt2$、两个 $\sqrt3$ 和两个 $-\sqrt3$。对角元就是各自的特征值，两个谱不同，例如 $A$ 有零特征值而 $B$ 没有。正负配对使两个矩阵的 $m_1,m_3$ 都为零。按定义 1.3，
$$
\begin{aligned}
m_2(A)&=\tfrac12\cdot0+\tfrac12\cdot2=1,
& m_4(A)&=\tfrac12\cdot0^2+\tfrac12\cdot2^2=2,\\
m_2(B)&=\tfrac45\cdot\tfrac12+\tfrac15\cdot3=1,
& m_4(B)&=\tfrac45\cdot(\tfrac12)^2+\tfrac15\cdot3^2=2.
\end{aligned}
$$
把各自的对角线重复任意多遍，这些谱矩不变，零特征值的比例却始终一个为 $1/2$，一个为零。因此，即使维数不断增大，这四个矩也不足以区分这两种谱分布。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 对定义 1.8 的闭路 $\gamma$，令 $S(\gamma)$ 是在其中出现奇数次的边标签集合，令 $Z_\gamma$ 是四步的符号乘积。按命题 1.9 的证明，若 $S(\gamma)$ 为空，则 $Z_\gamma=1$；否则 $\mathbb E Z_\gamma=0$，且 $Z_\gamma$ 等于 $S(\gamma)$ 内各符号的乘积。中心化之后，闭路展开式里只剩后一类。两条这类闭路 $\gamma,\eta$ 的乘积期望为 $1$，当且仅当 $S(\gamma)=S(\eta)$；否则至少有一个独立符号仍出现奇数次，乘积期望为零。因此
$$
\operatorname{Var}(m_4(W_n))
=\frac1{n^6}\#\{(\gamma,\eta)\in([n]^4)^2:S(\gamma)=S(\eta)\ne\varnothing\}.
$$

对右侧计入的一对闭路，它们共享至少一条边，故两条闭路的并图连通。两条闭路共有八步，而每个用到的标签在合起来的八步中出现偶数次，因此并图至多有四条不同的边。若并图有 $v$ 个顶点，从任一顶点开始，每次用一条边接上一个新顶点，连通性保证可以一直做完。这样用了 $v-1$ 条不同的非自环边，所以 $v\le5$。

若 $v=5$，四条边全是在上述过程中接入的，没有自环，也没有环：每次只把一个新顶点用一条边接到已有部分，不会造成环。此时删去任一条边，其两端就不再连通，否则另一条通路会和被删的边合成一个环。对任一条闭路，每走过这条边一次，就在删边后的两侧之间切换一次；回到起点的一侧要求切换偶数次。因而每条边在单条闭路中都出现偶数次，与 $S(\gamma)\ne\varnothing$ 矛盾。并图至多有四个顶点。

要上界计数，可以先取一个长度为四的顶点列表，允许重复以便为不足四个顶点的情况补位，再给两条闭路的八个位置各选一个列表项。每对被计入的闭路都能这样表示，所以总数至多 $n^4\,4^8$，方差至多 $4^8/n^2$。要下界计数，只取两条闭路相同、且其四个位置的标签两两不同的配对。这样的单条闭路有四条不同的边，每条出现一次，故配对确实被计入。当 $n\ge6$ 时，这给出至少 $n(n-1)(n-2)(n-3)\ge n^4/8$ 对，方差至少为 $1/(8n^2)$。

最后，命题 1.10 给出 $\mathbb E[m_4(W_n)]-2=-1/n$。把 $m_4(W_n)-2$ 写成中心化部分加这个常数，平方取期望时交叉项为零。因此
$$
\mathbb E[(m_4(W_n)-2)^2]
=\operatorname{Var}(m_4(W_n))+\frac1{n^2}
\le \frac{4^8+1}{n^2}.
$$
在 $|m_4(W_n)-2|>\delta$ 的事件上，平方误差至少为 $\delta^2$，故该事件的概率至多为 $(4^8+1)/(\delta^2n^2)$，随 $n$ 增大趋于零。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 二阶矩由命题 1.4 算得 $\mathbb E[m_2(W_n)]=n^{-2}(n(n-1)+nv)=(n-1+v)/n$。对四步闭路，含只出现一次的边的期望都为零，因此只剩命题 1.10 中的模式，但各模式的权重现在不同。分别考虑：

- 三个顶点的两个树型共有 $2(n)_3$ 种具体闭路，使用的两条非对角边各出现两次，故每项期望为 $1$。
- 每个无序顶点对内，四次跨越让同一条非对角边出现四次，选起点有两种，于是合计为 $(n)_2\mu_4$。若跨越两次，则还需在同一顶点走两次自环；另一个顶点恰好在四个位置中出现一次，选它及其位置共有八种。每项期望是 $v$，来自非对角二阶矩 $1$ 与对角二阶矩 $v$ 相乘。这类合计 $4(n)_2v$。
- 一个顶点时，同一个对角元素使用四次，共贡献 $n\kappa_4$。

所以
$$
\mathbb E[m_4(W_n)]
=\frac{2(n)_3+(\mu_4+4v)(n)_2+n\kappa_4}{n^3}.
$$
公平符号模型有 $\mu_4=v=\kappa_4=1$，于是结果是 $m_2$ 的期望 $1$ 和 $m_4$ 的期望 $2-1/n$。零对角公平符号模型有 $\mu_4=1$、$v=\kappa_4=0$，于是得到 $(n-1)/n$ 和 $(n-1)(2n-3)/n^2$，与练习 1.2 一致。$n=1$ 时两式分别只保留 $v,\kappa_4$，不需要另取不同的顶点。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 列出步词及包含终点的顶点序列：

| Dyck 路 | 闭路顶点 |
| --- | --- |
| $UUUDDD$ | $1,2,3,4,3,2,1$ |
| $UUDUDD$ | $1,2,3,2,4,2,1$ |
| $UUDDUD$ | $1,2,3,2,1,4,1$ |
| $UDUUDD$ | $1,2,1,3,4,3,1$ |
| $UDUDUD$ | $1,2,1,3,1,4,1$ |

它们都满足前缀非负，且互不相同；引理 2.4 已给出恰有 $C_3=\binom63/4=5$ 条，所以列完了。每条的四个顶点可依次赋给互异的 $[n]$ 元素，共 $(n)_4$ 种；每条树边用两次，乘积的期望为 $1$。六步迹展开因子为 $n^{-4}$，五类之和是 $5(n)_4/n^4$。其它闭路里，只要有单次边就消失；其余非树型至多用三个顶点，至多有常数乘 $n^3$ 种，每项期望绝对值至多为 $K_6$。再乘 $n^{-4}$，得到 $O(1/n)$ 的剩余项。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 由对称性和命题 1.4，
$$
m_2(W_n)=\frac1{n^2}\left(\sum_{i=1}^n (X_{ii}^{(n)})^2+2\sum_{i<j}(X_{ij}^{(n)})^2\right).
$$
上三角元素的平方仍相互独立；每项的方差是其原元素的第四矩减去二阶矩平方。因此
$$
\operatorname{Var}(m_2(W_n))=\frac{n(\kappa_4-v^2)+4\binom n2(\mu_4-1)}{n^4}.
$$
因非对角项在迹里出现两次，权重 $2$ 的平方 $4$ 出现在方差里。公平符号模型的两种平方都恒等于 $1$，方差为零；零对角且 $\mu_4=3$ 时，方差为 $4(n-1)/n^3$。这也显示，即使二阶矩的均值趋于同一个值，其有限维波动仍取决于所抽取的元素分布。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 对任意 $0<\epsilon<1$，取
$$
f_\epsilon(x)=\max\bigl(0,1-4|x-(2-\epsilon/2)|/\epsilon\bigr).
$$
它非负、连续、有界，支撑在 $(2-\epsilon,2)$ 内，且在该区间中的一个非空开区间严格为正，所以半圆密度给出 $\int f_\epsilon\,d\mu_{\mathrm{sc}}>0$。由弱收敛，对所有充分大的 $n$，$\int f_\epsilon\,d\mu_{A_n}>0$，即至少有一个特征值落在 $(2-\epsilon,2)$。故 $\liminf_n\lambda_{\max}(A_n)\ge2-\epsilon$。令 $\epsilon\downarrow0$。对 $f_\epsilon(-x)$ 作相同论证，得到 $\limsup_n\lambda_{\min}(A_n)\le-2$。两个论证都只要求在指定小区间中有质量，不控制区间外的特征值。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 写 $\ell_n$ 为被换掉的特征值。对每个固定正整数 $k$，
$$
\frac{|\ell_n|^k}{n}
\le \frac1{\sqrt n}\left(\frac1n\sum_{i=1}^n|\lambda_i(A_n)|^{2k}\right)^{1/2}
=\frac{\sqrt{m_{2k}(A_n)}}{\sqrt n}\longrightarrow0.
$$
另 $\log^k(n+1)/n\to0$，例如令 $t=\log(n+1)$，利用指数函数增长快于固定次数的多项式。故 $m_k(B_n)-m_k(A_n)=(\log^k(n+1)-\ell_n^k)/n$ 趋于零，零阶矩始终为 $1$。然而 $\lambda_{\max}(B_n)\ge\log(n+1)\to\infty$。对任意有界连续 $f$，改一个特征值至多改变 $\int f\,d\mu_{A_n}$ 共 $2\|f\|_\infty/n$。整体谱的弱极限看不见这一点，不和定理 2.11 的结论矛盾；$B_n$ 也不必来自那个定理的随机模型。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 取 $A=0$，$B=\operatorname{diag}(I_r,0_{n-r})$。差矩阵秩为 $r$。当 $t=1/2$ 时，$N_A(t)=n$，$N_B(t)=n-r$，差恰为 $r$，对 $r=0$ 或 $n$ 也成立。再令 $A_n=0$，$B_n=\operatorname{diag}(n,0,\ldots,0)$。此时差矩阵对每个 $n\ge1$ 的秩为一，且 $\mu_{A_n}=\delta_0$。由命题 3.1，$\mu_{B_n}\Rightarrow\delta_0$；也可直接看 $\mu_{B_n}=(1-1/n)\delta_0+(1/n)\delta_n$。但两最大特征值分别为 $0$ 和 $n$，相差发散。秩界约束的是谱的计数，不是移动距离。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** $G_{A,u}(x)$ 在 $x>a$ 连续、严格递减且为正；上界 $G_{A,u}(x)\le1/(x-a)$ 保证它在无穷远处趋于零。若 $L$ 有限，对每个 $x>a$ 都有 $G_{A,u}(x)<L$，因为在 $a$ 与 $x$ 之间还可取一个值更大的点。因此其值域为 $(0,L)$，$L=\infty$ 时解释为所有正数。由命题 3.3，右侧根存在当且仅当 $1/\tau<L$，等号时无右侧根。

最大特征值处在 $\nu_{A,u}$ 中的质量为 $p=\|\Pi_a u\|^2$，其贡献是 $p/(x-a)$，所以 $p>0$ 时 $L=\infty$。若 $p=0$，有限和中只剩 $t<a$ 的谱点，每项在 $x\downarrow a$ 时有有限值，故 $L$ 有限且为正。

在给定的二阶例子中，$a=2$，$\nu_{A,u}=\delta_0$，故 $G_{A,u}(x)=1/x$，$L=1/2$。扰动后的矩阵是 $\operatorname{diag}(\tau,2)$：$\tau<2$ 时最大谱点是 $2$；$\tau=2$ 时 $2$ 有重数两且无右侧根；$\tau>2$ 时 $\tau$ 是唯一右侧根。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 写 $G=G_{A,u}$。函数 $(\tau,x)\mapsto\tau G(x)-1$ 在正强度和 $x>a$ 的区域可微，且对每个根，关于 $x$ 的偏导 $\tau G'(x)$ 严格小于零。所以隐函数定理在每个根附近给出可微的 $x(\tau)$；在重叠的邻域上，命题 3.3 的唯一性保证所得函数一致。求导得
$$
x'(\tau)=-\frac{G(x(\tau))}{\tau G'(x(\tau))}
=-\frac{1}{\tau^2G'(x(\tau))}
=|\langle u,v(\tau)\rangle|^2.
$$
该值严格为正是因为 $G'<0$，至多为 $1$ 是因为 $u,v$ 都是单位向量。在例题 3.4 中，对显式表达式求导有 $x'(\tau)=(1+\tau/\sqrt{\tau^2+4})/2$，代入 $\tau=3/2$ 得 $(1+3/5)/2=4/5$，正是例题计算的投影长度平方。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** $e_n$ 是 $A_n$ 对应 $q_{n,n}$ 的特征向量，因此方向谱测度为 $\delta_{q_{n,n}}\Rightarrow\delta_2$，不满足定理 3.6 的第二个假设。扰动只把最后一个对角元变成 $q_{n,n}+\tau$，其它对角元不变。因为 $\tau>0$ 且 $q_{n,n}$ 本是最大值，扰动后的最大特征值趋于 $2+\tau$。经验谱仍弱收敛到半圆分布，由命题 3.1 或直接改动一个点的质量即可推出。特别地 $\tau=1/2$ 时该方向产生 $5/2$ 的极限，而例题中均匀分量方向只得到 $2$。两者背景经验谱甚至逐个 $n$ 都一样，并非背景谱不同导致了这个差异。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 令 $\widehat A_n=-A_n$，则 $\lambda_{\max}(\widehat A_n)=-\lambda_{\min}(A_n)\to2$。两张矩阵可使用同一组正交特征向量，只把特征值取反，所以 $\nu_{\widehat A_n,u_n}$ 是 $\nu_{A_n,u_n}$ 经 $x\mapsto-x$ 的推前测度。对有界连续检验函数 $f$，可把 $f(-x)$ 用在原序列上；由半圆分布的对称性，新方向谱测度仍收敛到 $\mu_{\mathrm{sc}}$。现在 $-B_n=\widehat A_n+\tau u_nu_n^\top$，定理 3.6 可直接用在 $-B_n$。因此
$$
\lambda_{\min}(B_n)\longrightarrow
\begin{cases}
-2,&0<\tau\le1,\\
-(\tau+\tau^{-1}),&\tau>1.
\end{cases}
$$
当 $\tau>1$ 时，$-B_n$ 的外点特征向量也就是 $B_n$ 的最小特征值特征向量，重叠平方极限仍为 $1-\tau^{-2}$。这只用了原矩阵的下谱边收敛，没用其上谱边的任何界。

</div>
