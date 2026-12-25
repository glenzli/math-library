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


## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** $m_1(S_n)=(pn)^{-1}\sum_{i,j}X_{ij}^2$，所以期望为一，由平方项的独立性，其方差为 $(\mu_4-1)/(pn)$。对于 $m_2$，(4.2) 的积有形状 $X_{ij}X_{i'j}X_{i'j'}X_{ij'}$。若两组指标都相等，则贡献 $pn\mu_4$；只等行指标时，贡献 $pn(n-1)$；只等列指标时，贡献 $pn(p-1)$；两组都不等时四条边不同，期望为零。故
$$
\mathbb E m_2(S_n)=\frac{\mu_4+n+p-2}{n}.
$$
公平符号的 $\mu_4=1$，因此第一谱矩恰为一、方差为零，第二谱矩期望为 $1+(p-1)/n$。标准实高斯的 $\mu_4=3$，两个期望分别是一与 $1+(p+1)/n$，第一谱矩方差为 $2/(pn)$。四阶矩的影响在这里是有限维修正，不改变固定长宽比下的第二谱矩极限。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** $\gamma=1$ 时每棵树的权都为一，去子树和回父顶点的步词恰是第二章引理 2.4 中的 Dyck 路，故总数是 $C_k=(k+1)^{-1}\binom{2k}{k}$。另一方面，对 $k\ge1$，式 (4.6) 的二项式和等于 $(1/k)[u^{k-1}](1+u)^{2k}$，即
$$
\frac1k\binom{2k}{k-1}=\frac1{k+1}\binom{2k}{k}.
$$
$k=0$ 时两边都为一。这等于第二章标准半圆分布的第 $2k$ 阶矩，即把 Wigner 矩阵平方后的第 $k$ 阶极限矩。不是说协方差的第 $k$ 阶矩等于未平方 Wigner 矩阵的同阶矩。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 每个上步新建一个顶点；从深度零的行根出发，走完该上步后若在偶深度，则是非根行顶点，否则是列顶点。逐个记录三次上步到达的深度：

| 步词 | 三个新点的深度 | 非根行数 | 列数 | 权重 |
| --- | --- | ---: | ---: | ---: |
| $UUUDDD$ | $1,2,3$ | $1$ | $2$ | $\gamma$ |
| $UUDUDD$ | $1,2,2$ | $2$ | $1$ | $\gamma^2$ |
| $UUDDUD$ | $1,2,1$ | $1$ | $2$ | $\gamma$ |
| $UDUUDD$ | $1,1,2$ | $1$ | $2$ | $\gamma$ |
| $UDUDUD$ | $1,1,1$ | $0$ | $3$ | $1$ |

第三列不同，因为有些树沿深度走得远，有些树不断回到根再接列叶。行根的选择已由归一化抵掉，计权只看剩下的新行，所以加起来得到 $1+3\gamma+\gamma^2$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 若 $XX^\top u=\lambda u$ 且 $\lambda>0$，$X^\top u$ 非零，且 $X^\top X(X^\top u)=\lambda X^\top u$。反向用 $\lambda^{-1}X$，即在相应特征空间上互逆。因此不除以任何尺度时两者的所有正特征值（含重数）相同。换成 $S_n,T_n$，正特征值的比例为 $1/\gamma_n$，而归一化分母从 $p_n$ 变成 $n$，所以对 $k\ge1$，
$$
m_k(T_n)=\frac{p_n}{n}\gamma_n^{-k}m_k(S_n)=\gamma_n^{1-k}m_k(S_n).
$$
式 (4.6) 中把 $r$ 与 $k+1-r$ 配对，因两二项式的乘积不变，指数 $r-1$ 与 $k-r$ 对称，因此 $\gamma^{1-k}M_k(\gamma)=M_k(1/\gamma)$。若 $X_n$ 的秩为 $r_n$，两边的零谱个数分别为 $p_n-r_n$ 与 $n-r_n$，且各自除以不同的阶数。特别地，第零矩是两边各自的一，而不是跟正阶矩一起乘 $\gamma_n$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 设 $S_{Y,n}=Y_nY_n^\top/n$。把条目平方求和可得
$$
m_1(S_n')=m_1(S_{Y,n})+\frac{2a}{p_n n}\sum_{i,j}Y_{ij}+a^2.
$$
中间平均值均值为零，方差为 $1/(p_n n)$，对 $n$ 求和有限。切比雪夫不等式和 Borel–Cantelli 引理给出它几乎必然趋零。第一项由定理 4.4 趋一，故第一结论成立。又
$$
\frac{\|Y_n\|}{\sqrt{p_n n}}
=\left(\frac{\lambda_{\max}(S_{Y,n})}{p_n}\right)^{1/2}
\le \left(\frac{m_2(S_{Y,n})}{p_n}\right)^{1/4}\longrightarrow0,
$$
其中用到 $\lambda_{\max}^2\le\operatorname{Tr}(S_{Y,n}^2)$。而 $\|a\mathbf 1_{p_n}\mathbf 1_n^\top\|=|a|\sqrt{p_n n}$，所以由范数的三角及反三角不等式，
$\|X_n\|/\sqrt{p_n n}\to |a|$。平方后便得 $\lambda_{\max}(S_n')/p_n\to a^2$。这个外点大到足以改变一阶矩，不能把条目非零均值省略成无关条件。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** $\gamma=1$ 时 $a_\gamma=0,\ b_\gamma=4$，没有零点原子。若 $V$ 服从标准半圆律，则 $V^2$ 在 $0<x<4$ 的密度有两个原像的贡献，等于
$$
\frac{1}{2\sqrt x}\frac{\sqrt{4-x}}{2\pi}
+\frac{1}{2\sqrt x}\frac{\sqrt{4-x}}{2\pi}
=\frac{\sqrt{4-x}}{2\pi\sqrt x}.
$$
这恰是 (5.4) 的密度，亦与练习 4.2 的偶阶矩关系吻合。由于 $\sqrt{4-x}=2+O(x)$，积分给
$$
\mu_1([0,\epsilon])=\frac2\pi\sqrt{\epsilon}+O(\epsilon^{3/2}).
$$
密度虽在零点附近无界，区间质量还是趋于零；若零点有原子，则区间质量趋于该原子的大于零的权重。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 当 $\gamma=4$ 时，$a_4=1,\ b_4=9$，零点质量为 $3/4$。$z=10$ 在谱段右侧，选 $D_4(10)=\sqrt{(10-1)(10-9)}=3$，代入 (5.5) 得 $(10+3-3)/80=1/8$。$z=-1$ 在左侧，则 $D_4(-1)=-\sqrt{(-1-1)(-1-9)}=-2\sqrt5$，故 $G_4(-1)=-(1+\sqrt5)/4$。$z=10$ 大于测度支撑上所有 $x$，所以 $(z-x)^{-1}>0$；$z=-1$ 小于所有 $x$，所以被积函数为负。正负平方根若不按这个连通分支选取，就不对应同一个柯西变换。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 正特征值的总质量是 $1/\gamma$，故条件密度为 $\gamma w_\gamma(x)/x$。再取 $x=\gamma y$，并乘 Jacobian $\gamma$，得到 $y$ 的密度
$$
\gamma^2\,\frac{w_\gamma(\gamma y)}{\gamma y}
=\frac{\sqrt{(b_\gamma/\gamma-y)(y-a_\gamma/\gamma)}}{2\pi\gamma^{-1} y}
\quad\left(a_\gamma/\gamma<y<b_\gamma/\gamma\right).
$$
$a_\gamma/\gamma=a_{1/\gamma}$、$b_\gamma/\gamma=b_{1/\gamma}$，而 $1/\gamma<1$ 的分布在零点没有原子，故此为 $\mu_{1/\gamma}$。练习 4.4 的 $X_n^\top X_n/p_n$ 把共有正特征值的尺度除以 $\gamma_n$，并从 $p_n$ 个位置变为 $n$ 个位置，恰好移除了原来那批有正极限比例的补零位置。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 写 $u=\mathbf 1_{p_n}$、$v=\mathbf 1_n$。展开有
$$
X_nX_n^\top-Y_nY_n^\top
=a(Y_nv)u^\top+a u(Y_nv)^\top+a^2 n\,uu^\top.
$$
右边的列都落在 $\operatorname{span}\{u,Y_nv\}$ 中，所以秩至多二。由命题 3.1，除以 $n$ 后的两个经验分布函数相差至多 $2/p_n$；结合定理 5.3，两者共享整体谱极限。样本均值中心化就是右乘 $I-vv^\top/n$，其将 $v$ 送到零，所以 $X_n(I-vv^\top/n)=Y_n(I-vv^\top/n)$。但不减样本均值时，练习 4.5 已表明一阶矩分别趋于 $1+a^2$ 与一，故并非所有矩都相同。被低秩比较忽略的少数谱点可能位置很大，对有界连续函数与对幂函数的影响不同。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** $a_\gamma>0$ 时，$a_\gamma/2$ 是极限分布函数的连续点，且 $\mu_\gamma([0,a_\gamma/2])=\mu_\gamma(\{0\})$。弱收敛给出 $\mu_{S_n}([0,a_\gamma/2])$ 的极限，而推论 5.4 给出 $\mu_{S_n}(\{0\})$ 的同一个极限。两者相减，即得题中的结论。

固定同时满足定理 4.4 与定理 5.3 的一个样本，把矩阵按特征值排成对角阵。任选 $a_\gamma<c<d<b_\gamma$；连续密度在该区间严格为正，故对于充分大的 $n$ 至少存在一个特征值落在 $(c,d)$。每次将这样一个特征值改为 $1/p_n$，仍为正，因此零点次数不变。经验分布函数变化至多 $1/p_n$；对于任意固定 $k\ge1$，谱矩变化在绝对值上至多 $(d^k+p_n^{-k})/p_n$。这就保留了全部指定的极限。新的最小正特征值至多 $1/p_n$，因而趋于零。构造只说明整体收敛的信息不足，不声称原随机协方差模型实际有这样的孤立谱点。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**解 6.1。** $G_\mu(z)=1/(4(z+1))+3/(4(z-2))$。区间 $(-1,2)$ 中没有原子，但（6.3）对两端各算一半，读数为 $\tfrac12(\tfrac14+\tfrac34)=\tfrac12$。对 $t_0=-1$，式（6.4）中第一个原子贡献 $1/4$，另一个给 $(3/4)\eta^2/(9+\eta^2)$ 并趋零；对 $t_0=2$，两项角色交换，得到 $3/4$。所以反演所取的半端点质量必须和开区间质量分开。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**解 6.2。** 对 $t$ 在 $[-1,1]$ 上积分给
$$
(P_\eta*\mu)(x)=\frac{1}{2\pi}
\left(\arctan\frac{1-x}{\eta}+\arctan\frac{1+x}{\eta}\right).
$$
若 $|x|<1$，两个反正切都趋向 $\pi/2$，结果为 $1/2$。在 $x=\pm1$ 时一个为零，另一个趋向 $\pi/2$，结果为 $1/4$。若 $|x|>1$，二者趋向相反的极限，和为零。端点虽有正的平滑密度极限，但 $-\eta\operatorname{Im}G_\mu(x+i\eta)=\pi\eta(P_\eta*\mu)(x)\to0$，由（6.4）端点没有原子。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**解 6.3。** 点态有 $|(z-t)^{-1}|\le1/\eta$，且只在 $t=x$ 时取等。若 $\mu$ 在 $t\ne x$ 处有正质量，那么 $1/\eta-|(z-t)^{-1}|$ 是非负且在一个正测度集合上为正的可积函数，积分严格为正。由积分三角不等式得 $|G_\mu(z)|<1/\eta$。反过来 $\mu=\delta_x$ 时直接取等。矩阵情形，$R_A(z)$ 经实正交特征基为对角矩阵，其算子范数是 $\max_{\lambda\in\operatorname{spec}A}|z-\lambda|^{-1}$，所以只要 $x$ 是一个特征值就取等；无需所有特征值都等于 $x$。迹平均取等与算子范数取等要求不同。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**解 6.4。** 对每个非实 $z$，$G_{\mu_j}(z)=1/(z-j)\to0$。任何概率测度在 $\eta>0$ 的读数满足 $-\operatorname{Im}G_\mu(x+i\eta)=\int\eta/((x-t)^2+\eta^2)\,d\mu(t)>0$，因此不能恒等于零。直接看弱极限：对每扇紧支撑的连续窗 $\chi$，$\int\chi\,d\mu_j$ 最终都为零。若存在概率测度弱极限 $\mu$，就可选 $0\le\chi\le1$ 紧支撑、在某个质量超过 $1/2$ 的区间上等于一，则 $\int\chi\,d\mu\ge1/2$ 与积分极限矛盾。丢掉的是整个概率质量，不只是某些矩。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**解 6.5。** 由分段微积分基本公式及 $h(+\infty)=0$，$h(t)=-\int_t^\infty h'(s)\,ds$。绝对可积性保证可交换测度与 $s$ 的积分，故 $\int h\,d\mu=-\int F_\mu(s)h'(s)\,ds$。两者作差并用 $\|F_{\mu_A}-F_{\mu_B}\|_\infty\le r/n$，得到一般界。平台窗从 $0$ 线性升到 $1$ 再降回 $0$，每一侧边坡的 $|h'|$ 积分都是 $1$，中间平台和外面都是 $0$，故界为 $2r/n$，不随平台或边坡正宽度而改变。改变宽度会改读数，但不会改这个总变差界。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**解 7.1。** 第二块只有 $d$，故从第一列的线性系统消元得到
$$
(R_H)_{11}=\frac{1}{z-a-b^2/(z-d)}.
$$
在所给例子中为 $1/(i-4/i)=1/(5i)=-i/5$。另一方面，特征值是 $2,-2$，相应单位特征向量在第一坐标上的平方权重各为 $1/2$。因此同一读数是 $\tfrac12((i-2)^{-1}+(i+2)^{-1})=-i/5$。两种写法分别用了主子矩阵和整矩阵的谱。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**解 7.2。** 每个 $v_j^2=1/n$ 恒成立，故对角项恰为 $\operatorname{tr}B/n=3/n$，完全没有波动。非对角项为 $2i v_1v_2+4v_2v_3$，每项期望为零。其中心化平方模可直接展开，混合项的实部为零（一个系数纯虚，另一个实），也可用 $v_1,v_3$ 中心化检验。故平方模期望为 $4/n^2+16/n^2=20/n^2$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**解 7.3。** $B_n$ 的谱是一个 $\theta_n$ 与 $n-1$ 个零，因此
$$
G_{\mu_{B_n}}(z)-G_{\mu_{A_n}}(z)=\frac1n\left(\frac1{z-\theta_n}-\frac1z\right)
=\frac{\theta_n}{nz(z-\theta_n)} .
$$
因为两项的模都不超过 $1/\eta$，差的模至多 $2/(n\eta)$，这个界不依赖 $\theta_n$。甚至可把常数改为 $1$：对每个实数 $t$，$(z-t)^{-1}$ 在以 $-i/(2\eta)$ 为圆心、$1/(2\eta)$ 为半径的圆上，直接取平方模可核对，故两项相距不超过直径 $1/\eta$。最大特征值从 $0$ 移到 $\theta_n$，可能任意远；在归一化读数中，它只贡献 $1/n$ 的质量，不产生矛盾。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**解 7.4。** 方程 $u^2-i\eta u+1=0$ 的根是 $u_\pm=i(\eta\pm\sqrt{\eta^2+4})/2$。$u_-$ 在下半平面，是 $G_{\rm sc}(i\eta)$；另一根在上半平面，其虚部至少为 $\eta$。当 $\operatorname{Im}w\le0$ 时，$|w-u_+|\ge\eta$，而 $|z-w|\le\eta+1/\eta$。利用恒等式
$$
|(w-u_-)(w-u_+)|=|z-w|\left|w-\frac1{z-w}\right|
$$
得到 $|w-u_-|\le (1+\eta^{-2})\epsilon$。也可把分母 $\eta$ 换成更大的实际虚部 $\operatorname{Im}u_+$，从而得到更小的常数。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**解 7.5。** 取 $0<\delta<(b-a)/2$。用连续函数 $f_-$ 从端点的 $0$ 线性升到 $[a+\delta,b-\delta]$ 上的 $1$，在区间外为零；用 $f_+$ 在 $[a,b]$ 上等于 $1$，向外经过宽 $\delta$ 的线性边坡变成零。则 $0\le f_-\le\mathbf 1_{(a,b)}\le f_+$。对两条不等式分别积分，将 $\mu_{H_n}$ 的上、下偏差用 $\int f_\pm\,d(\mu_{H_n}-\mu_{\rm sc})$ 及 $\int(f_+-f_-)\,d\mu_{\rm sc}$ 控制。固定 $\delta$ 时，定理 7.3 使前两个积分在 $L^1$ 中趋零；最后一项仅覆盖端点附近宽 $2\delta$ 的小区间，因半圆分布无原子而随 $\delta\downarrow0$ 趋零。于是落入 $(a,b)$ 的比例在 $L^1$ 中收敛。整个过程先选固定逼近函数再令 $n$ 大，没有对缩短区间的统一误差；并且区间的真质量可能随 $n$ 同时变小，需要额外估计才能谈相对误差。

</div>


## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 当 $v=u$，两族的增量方差都为零。当 $v=-u$，$X$ 增量仍为零，因为 $X_{-u}=X_u$；而 $Y_{-u}=-Y_u$，$\operatorname{Var}(Y_u-Y_{-u})=4\cdot(4/n)=16/n$。当 $u\perp v$，分别为 $4/n$ 和 $8/n$。正交时 (8.1) 给 $\mathbb E X_uX_v=0$，两者联合高斯，所以独立；$v=\pm u$ 时则只观察到了同一读数。这里单条 Rayleigh 商的方差总为 $2/n$，看不出方向之间的区别。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 对 $(Z,Z)$，最大值是 $Z$，均值为零。若 $U,V$ 独立服从标准正态，$\max(U,V)=(U+V+|U-V|)/2$。差 $U-V\sim\mathcal N(0,2)$，由标准正态绝对值的均值 $\sqrt{2/\pi}$ 得 $\mathbb E\max(U,V)=1/\sqrt\pi$。两组坐标的方差都是一，但是两读数的分歧大小不同，解释了非零的差值。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 令 $x=(a-d)/2$，$y=b$。它们独立，联合密度为 $\pi^{-1}e^{-x^2-y^2}$，故半径 $R=\sqrt{x^2+y^2}$ 的分布函数（$r\ge0$）为
$$
\mathbb P(R\le r)=\int_0^{2\pi}\int_0^r \pi^{-1}e^{-s^2}s\,ds\,d\theta=1-e^{-r^2}.
$$
于是 $\mathbb E R=\int_0^\infty e^{-r^2}\,dr=\sqrt\pi/2$。而 $\mathbb E[(a+d)/2]=0$，所以最大特征值的期望正好是这个值。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 让 $2e^{-nt^2/4}=\delta$，则 $t=2\sqrt{\log(2/\delta)/n}$。全部特征值的绝对值最大者等于算子范数，因而区间 $[-2-t,2+t]$ 同时覆盖所有特征值，概率至少 $1-\delta$。当 $\delta=n^{-2}$ 时，额外半宽是 $2\sqrt{(2\log n+\log 2)/n}$。这给一个可用的置信宽度，不是谱边涨落的精确阶。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 令 $V_n=\|H_n\|_{\rm op}$，用尾积分
$$
\mathbb E V_n^2=\int_0^\infty 2s\,\mathbb P(V_n>s)\,ds
\le4+4\int_0^\infty (2+t)e^{-t^2/4}\,dt<\infty,
$$
其中对 $s>2$ 令 $s=2+t$，且 $n\ge1$。这个上界对 $n$ 统一。于是 $\sup_n\mathbb E[|\lambda_{\max}(H_n)|\,\mathbf1_{\{|\lambda_{\max}|>K\}}]\le\sup_n\mathbb E V_n^2/K\to0$；用定理 8.4 的几乎必然收敛，在固定截断区间先用有界收敛，随后令 $K\to\infty$，得到期望收敛。半圆律只控制经验测度；拿一枚特征值移到任意远处，对有界谱检验的影响仍不超过 $2\|f\|_\infty/n$，却足以改变最大值及其期望。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** $N=6$，所以 $T_3\sim\mathcal N(0,2)$、$S_3\sim(2/3)\chi^2_6$、$R_3\sim(2/3)\chi^2_5$。卡方均值等于自由度，方差为两倍自由度，故 $\mathbb E S_3=4,\ \operatorname{Var}(S_3)=16/3$。用 (9.2) 的独立性，
$$
\mathbb E(S_3\mid T_3)=\frac13T_3^2+\frac{10}{3}.
$$
条件期望依赖 $T_3$，再次说明虽不相关却不独立。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 连续线性映射 $(x,y)\mapsto ax+by$ 保持依分布收敛，故由定理 9.2 与极限独立性得 $\mathcal N(0,2a^2+4b^2)$；$a=b=0$ 时理解为在零点的质量。若把 $S_n-(n+1)$ 换成 $S_n-n$，整个变量恰多出常数 $b$，所以均值变为 $b$ 而方差不变。区分两种中心在这里是一步明确的平移，不是误差项。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 有序特征值为 $a=(4,1)$、$b=(2,0)$，左侧是 $(4-2)^2+(1-0)^2=5$。原矩阵按对角位置相减，Frobenius 平方是 $(4-0)^2+(1-2)^2=17$。若取 $B'=\operatorname{diag}(2,0)$，有序特征值不变，但 Frobenius 平方变成 $5$，恰好取等。矩阵特征值本身无位置标签；同一组特征值放在另一组共同特征向量上，会改变矩阵差而不改变有序谱的比较对象。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 绝对值函数为 $1$-Lipschitz，对非负变量取与常数 $r$ 的较小者仍是 $1$-Lipschitz。因此可取 $L=1$，由 (9.4) 得
$$
\mathbb P\left(|F_n-\mathbb E F_n|\le \frac2n\sqrt{\log(2/\delta)}\right)\ge1-\delta,\quad 0<\delta<1.
$$
与半圆积分比较还多出确定的 $\mathbb EF_n-\int\varphi_r\,d\mu_{\rm sc}$；(9.4) 对这个差没有任何估计。对有界的 $\varphi_r$，第七章可给这一差趋于零，但若要把它控制在 $1/n$ 的尺度，还要另做定量分析。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 对 $\varphi(x)=x$，$F_n=T_n/n\sim\mathcal N(0,2/n^2)$，其双尾精确值为 $2[1-\Phi(nt/\sqrt2)]$，这里 $\Phi$ 是标准正态分布函数。(9.4) 用 $L=1$ 给 $2e^{-n^2t^2/4}$，是同一高斯方差尺度上的指数上界而非精确值。对于 $\varphi(x)=x^2$，商 $|x^2-y^2|/|x-y|=|x+y|$（$x\ne y$）无统一上界，不能套定理；但此时 $F_n=S_n/n$，由命题 9.1 得其标准差 $(2/n)\sqrt{1+1/n}$，仍为 $1/n$ 量级。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** 有 $\operatorname{Tr}H^2=\sum_i H_{ii}^2+2\sum_{i<j}|H_{ij}|^2$。所以密度按独立实坐标分解：$H_{ii}$ 的方差为 $1/n$，每个 $H_{ij}$ 的实部、虚部各有方差 $1/(2n)$，都均值零。迹为对角项之和，故方差是 $n/n=1$。非对角处 $\mathbb E|H_{ij}|^2=1/n$，所以
$$
\mathbb E\operatorname{Tr}H^2
=n\cdot \frac1n+2\binom n2\cdot \frac1n=n.
$$

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** 变换 $\lambda_1=s-t/2,\lambda_2=s+t/2$ 的 Jacobian 绝对值为 $1$，且排序对应 $t>0$。$n=2$ 时高斯项是 $e^{-\lambda_1^2-\lambda_2^2}=e^{-2s^2}e^{-t^2/2}$，间距平方项为 $t^2$。有序联合密度因此是
$$
\left(\sqrt{2/\pi}\,e^{-2s^2}\right)
\left(\sqrt{2/\pi}\,t^2 e^{-t^2/2}\mathbf 1_{\{t>0\}}\right).
$$
两因子各积分为一，故独立，且 $s$ 为方差 $1/4$ 的中心高斯。对间距作 $u=t^2/2$ 的换元，$\int_0^\infty t^3e^{-t^2/2}\,dt=2\int_0^\infty ue^{-u}\,du=2$，故 $\mathbb E t=2\sqrt{2/\pi}$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** 在 $\mathbb R^2$ 展开 $(x-y)^2e^{-x^2-y^2}$，混合项积分为零，因为 $\int x e^{-x^2}dx=0$。其余两项各给 $\left(\int e^{-x^2}\,dx\right)\left(\int x^2e^{-x^2}\,dx\right)=\sqrt\pi\cdot\sqrt\pi/2$，故总积分 $\mathcal Z_2=\pi$。式 (10.3) 也给 $2!\,(2\pi)\,2^{-2}(0!)(1!)=\pi$。由于交换 $x,y$ 不改被积函数且对角线零测，有序开室积分为 $\pi/2$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** 实正交群的无穷小生成元 $K$ 为实反对称矩阵。对每个 $i<j$，独立角坐标 $K_{ij}$ 现在只有一个实自由度，不像反 Hermitian 情形可取实部、虚部两个。微分仍为 $\delta H_{ij}=(\lambda_j-\lambda_i)K_{ij}$，但它在一维实轴上的体积因子只有 $|\lambda_j-\lambda_i|$。各独立坐标相乘便得 $\prod_{i<j}|\lambda_j-\lambda_i|$，而不是平方；离散的特征向量符号选择只影响与特征值无关的常数。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** $\lambda_i=s+\eta_i$ 是从 $\mathbb R\times\{\sum_i\eta_i=0\}$ 到 $\mathbb R^n$ 的线性同构；选超平面上的欧氏 Lebesgue 测度，Jacobian 是常数。Vandermonde 因子只含差值 $\eta_i-\eta_j$，并有 $\sum_i\lambda_i^2=n s^2+\sum_i\eta_i^2$。故密度在这两个变量组上分解为一个 $e^{-n^2s^2/2}$ 因子和一个仅依赖 $\eta$ 的因子，定义域也是直积（即使排序，排序条件也只约束 $\eta$）。归一化后即得独立，$s$ 是均值零、方差 $1/n^2$ 的高斯。这与 $\operatorname{Tr}H=ns$ 的方差为一相符。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** $n=2$ 时 $\phi_0(x)=\pi^{-1/4}e^{-x^2/2}$，$\phi_1(x)=\sqrt2\,x\phi_0(x)$，故
$$
K_2(x,y)=\pi^{-1/2}e^{-(x^2+y^2)/2}(1+2xy).
$$
二阶行列式内的多项式部分为 $(1+2x^2)(1+2y^2)-(1+2xy)^2=2(x-y)^2$，于是
$$
\rho_2(x,y)=\frac2\pi(x-y)^2e^{-x^2-y^2}.
$$
它等于第十章中 $\mathcal Z_2=\pi$ 时的对称联合密度乘 $2!$，与二阶相关函数按有序互异标号对取和的约定一致。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** 由偶性，$\phi_0,\phi_1$ 的平方在半轴上的积分各为 $1/2$。交叉内积为
$$
\int_0^\infty\phi_0(x)\phi_1(x)\,dx
=\sqrt{2/\pi}\int_0^\infty x e^{-x^2}\,dx
=1/\sqrt{2\pi}.
$$
因此平均数为这两个平方积分之和 $1$。将 (11.2) 写作 $\int_AK_2(x,x)dx-\int_{A^2}|K_2(x,y)|^2\,dx\,dy$，后一积分是四个半轴内积的平方和，即 $1/4+1/4+2/(2\pi)=1/2+1/\pi$。故方差为 $1/2-1/\pi$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 因 $A,B$ 不交，积 $N_A N_B$ 的展开不含两次使用同一个标号的项。因此其均值是 $\int_{A\times B}\rho_2(x,y)\,dx\,dy$。代入二阶行列式，第一项的积分恰是 $\mathbb E N_A\,\mathbb E N_B$，抵消后得
$$
\operatorname{Cov}(N_A,N_B)=-\int_{A\times B}|K_n(x,y)|^2\,dx\,dy .
$$
右边为平方积分的相反数，故非正。$n=1$ 时也成立，因为相应二阶行列式恒零。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 令 $a=\phi_n,b=\phi_{n-1}$。由 (11.4)，
$$
(x^2-y^2)K_n(x,y)=(x+y)\bigl(a(x)b(y)-b(x)a(y)\bigr).
$$
记 $F=(x+y)a(x)b(y)$ 与 $G=(x+y)b(x)a(y)$。由三项递推和正交性，$\|xa\|_2^2=(2n+1)/n$、$\|xb\|_2^2=(2n-1)/n$，且 $\langle xa,b\rangle=\langle a,xb\rangle=1$。$\langle xa,a\rangle=\langle xb,b\rangle=0$，也即这些项的被积函数为奇函数。因此 $\|F\|_2^2=\|G\|_2^2=\|xa\|_2^2+\|xb\|_2^2=4$。展开 $\langle F,G\rangle$ 时，$x^2$ 或 $y^2$ 项各含 $\langle a,b\rangle=0$，只剩 $2xy$ 项，值为 $2\langle xa,b\rangle\langle a,xb\rangle=2$。故 $\|F-G\|_2^2=4+4-2\cdot2=4$，由 (11.3) 得方差为 $2$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** $z^{N_A}$ 等于 $\prod_{\ell=1}^n(1+(z-1)\mathbf 1_A(x_\ell))$。用 $n!^{-1}\det[\phi_j(x_i)]^2$ 的联合密度，展开两个行列式后逐坐标积分。每个坐标上的积分给
$$
\Gamma_{ij}=\int_{\mathbb R}\phi_i(x)\phi_j(x)(1+(z-1)\mathbf 1_A(x))\,dx
=\delta_{ij}+(z-1)(M_A)_{ij}.
$$
若固定第一个排列并重新标号，第二个排列的带符号乘积之和恰为 $\det\Gamma$；有 $n!$ 个第一个排列，抵消联合密度的因子，故得到所需行列式。取其 $z$ 的常数项就是 $\mathbb P(N_A=0)=\det(I-M_A)$。用练习 11.2 的半轴矩阵，两对角元为 $1/2$、两非对角元为 $1/\sqrt{2\pi}$，所以该概率为 $1/4-1/(2\pi)$。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** 第一项恒为 $0$，最后一项恒为 $1$；中间两个投币都失败的概率是 $(3/4)(1/4)=3/16$，都成功的概率也是 $3/16$。因此只能取 $1,2,3$，概率依次为 $3/16,5/8,3/16$。均值为 $1+1/4+3/4=2$，方差为两次非退化投币方差之和 $2(1/4)(3/4)=3/8$，空窗口概率为零。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 积分在 $A$ 与 $A^c$ 分割全空间，而全空间上的内积矩阵为 $I$，故 $M_{A^c}=I-M_A$。补窗的压缩特征值为 $1-\lambda_j$，生成函数为 $\prod_j(\lambda_j+z(1-\lambda_j))$；直接用 $N_{A^c}=n-N_A$，得到 $z^n\mathbb E[z^{-N_A}]$，化简为同一多项式，$z=0$ 时按多项式解释。从两方差表达式相同，或者直接从 $n-N_A$ 与 $N_A$ 相差确定的平移和符号，就知道两者方差一样。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 三种点对各以 $1/3$ 出现，$a$ 或 $b$ 各占两种，因此 $\mathbb EN_A=\mathbb EN_B=2/3$。两者同被选中只有一种点对，故 $\mathbb E N_A N_B=1/3$，而协方差为 $1/3-4/9=-1/9$。核在这两个不同位置上的元素是 $-1/3$，计数测度下跨窗积分就是它的模方 $1/9$，取负得到相同结果。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** 由独立拆分，指数矩等于 $\prod_j(1+(e^t-1)\lambda_j)$。因 $1+s\le e^s$，它不超过 $\exp((e^t-1)\sum_j\lambda_j)=\exp((e^t-1)\mu)$。对 $\Pr(N_A\ge k)$ 用指数 Markov 界后取所述 $t$，有
$$
\Pr(N_A\ge k)\le\exp(k-\mu-k\log(k/\mu)).
$$
这个上尾界使用同分布的总数，不要求原空间里不同位置的占据事件独立。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** 第一种计数是 $\mathrm{Bin}(n,1/n)$，均值为 $1$，方差为 $1-1/n$，生成函数 $(1+(z-1)/n)^n$ 趋于 $e^{z-1}$，即 Poisson$(1)$。第二种计数是 $\mathrm{Bin}(n,1/\sqrt n)$，均值为 $\sqrt n$，方差是 $\sqrt n-1$，这次满足方差发散，减均值除以标准差以后由推论 12.3 趋于标准高斯。两个例子均是独立投币表示，却不必得到同一种极限。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解答。** $N=1$ 时只有一个均匀点，落入长度 $L$ 的窗口概率为 $L$，方差为 $L(1-L)$。核恰为常量 $1$。代入式 (13.1)，第一项为 $2\int_0^L r\,dr=L^2$，第二项为 $2L(1/2-L)=L-2L^2$，相加恰得 $L-L^2$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解答。** 在标准模式 $3^{-1/2}e^{2\pi ijt/3}$ 下，对角元是 $L/3=1/2$。若频率差为非零整数 $d$，积分的模为 $|\sin(\pi d L/3)|/(\pi|d|)$；对 $|d|=1$ 是 $1/\pi$，对 $|d|=2$ 是零。共有四个差为 $\pm1$ 的非对角元，故 $\operatorname{tr}(M_A^2)=3/4+4/\pi^2$，计数方差 $3/2-(3/4+4/\pi^2)=3/4-4/\pi^2$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解答。** $K_\infty(r)=1-\pi^2r^2/6+O(r^4)$，故其平方为 $1-\pi^2r^2/3+O(r^4)$。用权重 $(L-|r|)_+$ 积分，常数项为 $L^2$，$r^2$ 项积分为 $2\int_0^L(L-r)r^2\,dr=L^4/6$，四阶余量积分为 $O(L^6)$。从 $L$ 减去这些项就得 $L-L^2+\pi^2L^4/18+O(L^6)$。在很短的窗口内，方差的一阶量级和均值为 $L$ 的 Poisson 计数相同；二阶已有负的差别，不能因此把计数律认成 Poisson。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解答。** 补区间计数的均值为它的长度 $\ell_N$。由独立表示，补区间的方差是 $\sum_j\lambda_j(1-\lambda_j)\le\sum_j\lambda_j=\ell_N$，于是趋于零。大窗口计数等于 $N$ 减去补区间计数，方差相同；但均值为 $N-\ell_N\to\infty$。窗口吸收了几乎全部已知总数，而不是累积了越来越多的独立噪声。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解答。** 充分大的奇数 $N$ 下 $N^{1/3}\le N/2$。定理 13.2 给方差 $(\log N)/(3\pi^2)+O(1)$，中心 $N^{1/3}$、标准化尺度 $\sqrt{\log N/(3\pi^2)}$。若 $L$ 固定，平均计数永远是 $L$，并且方差至多 $L$（投币表示中 $\lambda(1-\lambda)\le\lambda$），归一后单项的界 $1/s_N$ 不会因此趋零。这个论证只得到固定窗口的整数值计数极限，而不是高斯极限。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解答。** 对 $e_1$，整个方向权重在原来的特征值 $2$，故 $\nu=\delta_2$；扰动只是将矩阵换成 $\operatorname{diag}(3,0)$，方程 $1/(z-2)=1$ 在 $z>2$ 的根确为 $3$。对 $e_2$，$\nu=\delta_0$，扰动后是 $\operatorname{diag}(2,1)$，顶点仍为 $2$。此时 $1/z=1$ 的代数解 $z=1$ 不在原谱边右侧，不能当成谱外顶点。这两个模型的原始经验谱完全相同。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解答。** 在 (14.1) 令前 $k$ 个 $a_i=1$，其余为零，得到均值 $k/n$、方差 $\frac2{n+2}(k/n)(1-k/n)$。方差至多 $1/[2(n+2)]$；Chebyshev 给 $\sum_{i=1}^k V_i^2-k/n\to0$ 依概率，因此极限为 $p$。若各维球面向量已定义在一个概率空间上，(14.2) 的概率可和，不必假设不同维独立；Borel–Cantelli 还给出几乎必然收敛。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解答。** 前两种强度不超过 $1$，故极限均为 $2$；后两种为 $5/2$ 和 $10/3$。把 $\theta+\theta^{-1}$ 无条件用于 $1/2$ 会得到 $5/2$，恰好与实际超临界的 $\theta=2$ 同一个数字，却违反这里 $m(z)\in(0,1)$ 的根条件：$\theta m(z)=1$ 要求 $m(z)=2$，在 $z>2$ 不可能。$\theta=1$ 时两个公式给出同一个边界值 $2$，并无正的谱间隙。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解答。** $\ker P$ 的维数为 $n-r$，在这个子空间上任意单位向量 $x$ 都有 $x^\mathsf T(H+P)x=x^\mathsf THx\le\lambda_{\max}(H)$。Courant–Fischer 把 $\lambda_{r+1}(H+P)$ 写成全体 $n-r$ 维子空间的最大 Rayleigh 商的最小值。选 $\ker P$ 就得上界。取 $H=0$、$P=\operatorname{diag}(1,\ldots,1,0,\ldots,0)$，恰有 $r$ 个 $1$，它们均严格超过原谱边 $0$，所以不能把 $r$ 再减一。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解答。** 从 $3$ 到 $3.05$，与谱的距离至少 $0.9$。在该区间对方向谱积分的核 $(z-t)^{-j}$ 求导，导数绝对值至多 $j/0.9^{j+1}$。单位方向使方向谱质量为 $1$，故取 $j=1,2$ 两次得到 $0.05/0.9^2=5/81$ 和 $0.1/0.9^3=100/729$。只用了区间到谱的距离，不必知道实际权重。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解答。** 矩阵的迹为 $2+\theta$，两条对角线的差为 $2$，非对角元为 $\theta/2$。二阶对称特征值公式给 $z(\theta)=(2+\theta+\sqrt{4+\theta^2})/2$，从 (15.3) 得 $s(1)=(1+1/\sqrt5)/2$。也可取 $z=(3+\sqrt5)/2$，对原来两谱点各赋权 $1/2$，得 $q(z)=[(z-2)^{-2}+z^{-2}]/2=(5-\sqrt5)/2$。因 $\theta=1$，再由 (15.1) 取其倒数，恰是同一数值。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解答。** $-m'(2+\varepsilon)=\frac12[(2+\varepsilon)/\sqrt{4\varepsilon+\varepsilon^2}-1]=1/(2\sqrt\varepsilon)-1/2+O(\sqrt\varepsilon)$。这里展开的是极限测度的变换，不是有限样本变换。若令 $\varepsilon$ 随 $n$ 缩小，(14.3) 的紧区间会碰到谱边，原来控制分母的正常数就可能消失，甚至 $z_n$ 可能小于 $2$。正确的重叠证明对固定外部点先取 $n$ 极限，再使该点靠近边缘。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解答。** 顶点极限为 $10/3$，平方重叠极限为 $8/9$，所以最优系数极限为 $3(8/9)=8/3$，最小损失趋于 $9-(8/3)^2=17/9$。直接使用顶点，额外损失为 $(10/3-8/3)^2=4/9$，总损失趋于 $7/3$。直接用真实强度 $3$，额外损失趋于 $(3-8/3)^2=1/9$，总损失趋于 $2$。用 (15.4)，系数趋于 $\sqrt{100/9-4}=8/3$，额外损失趋零，总损失趋于 $17/9$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解答。** 将矩阵取负成为 $-H_n+2u_nu_n^\mathsf T$，其中 $-H_n$ 仍是 GOE。它的顶点趋于 $2+1/2=5/2$，对应的平方重叠趋于 $1-1/4=3/4$。取回原矩阵，最小特征值趋于 $-5/2$，平方重叠不变；沿该向量以实标量重建原信号 $-2u_nu_n^\mathsf T$，平方损失配方给最优系数 $-2s_n$，极限 $-3/2$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解答。** 在 $1$ 的左侧 $L=2$，一阶和二阶导数都为零；右侧 $L'=1-\theta^{-2}$、$L''=2\theta^{-3}$，在 $1$ 的右极限分别为 $0,2$。所以 $L$ 在 $1$ 可微但二阶导数在这里不存在。顺序取极限得到 $L(1+\varepsilon)-2=\varepsilon^2/(1+\varepsilon)\sim\varepsilon^2$，且 $s(1+\varepsilon)=(2\varepsilon+\varepsilon^2)/(1+\varepsilon)^2\sim2\varepsilon$。这是固定参数的大维极限在阈值附近的展开，不控制让 $\varepsilon=\varepsilon_n$ 随维度一起趋零时的随机波动。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** $w=W^{1/2}u=e_1$，故 $\widetilde S=\operatorname{diag}(4,0,0)$。记 $f=(1,-1,0)^\mathsf T/\sqrt2$，则 $e_1=(u+f)/\sqrt2$，所以 $x=\Sigma^{1/2}e_1=(\sqrt3u+f)/\sqrt2$。$S=2xx^\mathsf T$ 的唯一非零特征值是 $2\|x\|^2=4$。两个矩阵的核分别是 $e_1^\perp$ 与 $x^\perp$；这里 $x$ 有不为零的第二坐标，所以核不同。交换乘积给出核的维数相同，不给出同样的零特征向量。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** $b=(1+1/2)^2=9/4$，阈值为 $1/2$。前两种尖峰都不超过阈值，顶点趋于 $9/4$；最后一种由定理给 $2(1+1/4)=5/2$，谱隙为 $1/4$。在 $\theta=1/2$ 时，两个分段公式虽给同一个数，$g(b+)$ 却只是边缘右极限，并不存在严格在边缘外的极限根。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** 用 $g(z)=1/\theta$ 得 $\theta^2-(z-1-\gamma)\theta+\gamma=0$。对 $z>b$ 有 $z-1-\gamma>2\sqrt\gamma$，两个根正且乘积为 $\gamma$，故恰一根大于 $\sqrt\gamma$；应取 $\bigl[z-1-\gamma+\sqrt{(z-1-\gamma)^2-4\gamma}\bigr]/2$。给定数值时二次式是 $\theta^2-\tfrac54\theta+\tfrac14$，两个根为 $1$ 和 $1/4$，后者要求 $g(z)=4$ 而实际值域为 $(0,2)$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** 零点质量为 $1-1/4=3/4$，上边缘为 $(1+2)^2=9$，总体超额方差的阈值是 $2$（总体方向方差的阈值是 $3$）。零点原子给 $G_\gamma(z)$ 加上 $3/(4z)$，给 $g(z)$ 的原子贡献则恰为零，因为其核在 $x=0$ 取零。不能先删去 $G_\gamma$ 中的零原子再按全概率测度的恒等式 $zG_\gamma-1$ 计算；删去之后连续部分的总质量只剩 $1/4$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** 由旋转不变性，$\|PV\|^2$ 与 $\sum_{i=1}^k V_i^2$ 同分布。球面矩给均值 $k/p$，以及二阶矩 $[3k+k(k-1)]/[p(p+2)]$。减去均值的平方得方差 $2k(p-k)/[p^2(p+2)]$，至多 $1/[2(p+2)]$。由 Chebyshev 不等式，读数与 $k/p$ 的差趋零，故极限为 $\eta$。如果 $P$ 是随机谱投影且 $V$ 独立于生成 $P$ 的矩阵，可对 $P$ 条件化用同一上界；若从矩阵中专挑一条向量，独立性消失，结论不能照搬。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解答。** $\theta=2>\sqrt\gamma=1$，所以顶点趋于 $(1+2)(1+1/2)=9/2$，平方重叠趋于 $(1-1/4)/(1+1/2)=1/2$，投影平方误差趋于 $2(1-1/2)=1$。换符号只改变内积的符号，不改变平方、投影或顶点。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解答。** $\theta=3>2$，所以 $z_*=4(1+4/3)=28/3$，白噪声边缘是 $9$，差为 $1/3$。平方重叠趋于 $(1-4/9)/(1+4/3)=5/21$。谱的零部分不进入两个加权核 $x/(z-x)$ 和 $x/(z-x)^2$；从 $\widetilde S$ 到 $S$ 的向量变换也只除以顶点的平方根，不会除以零特征值。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解答。** 写 $r=\sqrt\gamma$。左段的顶点极限恒为 $b$，其一、二阶导数均为零。右段是 $1+\gamma+\theta+\gamma/\theta$，一阶导数 $1-\gamma/\theta^2$ 在 $r$ 处的右极限为零，二阶导数 $2\gamma/\theta^3$ 的右极限为 $2/r$。因而整个曲线一阶可微，二阶不连续拼接（在 $r$ 处二阶导数不存在）。重叠曲线的左导数为零，由 (17.3) 右导数为 $2/[r(1+r)]$。这些导数都是先固定参数取 $n$ 极限之后的运算；若 $\theta$ 随 $n$ 靠近阈值，证明中使用的固定谱隙和夹逼端点不再给出统一误差。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解答。** 根据练习 16.1，$\widetilde S$ 的顶端向量是 $e_1$，平方重叠 $1/2$；$S$ 的是 $(\sqrt3u+f)/2$，平方重叠 $3/4$。直接核算得 $\lambda_n=4$、$g_n(4)=(1/2)\cdot 2/(4-2)=1/2$、$H_n(4)=(1/2)\cdot2/(4-2)^2=1/4$。于是 (17.1) 给 $(1+2)/(4\cdot2^2\cdot1/4)=3/4$，和 $S$ 的结果一致。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解答。** 固定 $\theta>0$ 时，充分小的 $\gamma$ 保证超临界。$z_*=(1+\theta)(1+\gamma/\theta)\to1+\theta$，而
$$
1-c_\gamma(\theta)=\frac{\gamma/\theta+\gamma/\theta^2}{1+\gamma/\theta}
=\gamma(\theta^{-1}+\theta^{-2})+O(\gamma^2).
$$
因此平方重叠极限再趋于一。这是在每个固定正宽高比上先用定理，再令宽高比趋零；定理不带关于宽高比的统一速率，且其假设明确要求极限宽高比为正，不能直接替代联合极限中的新证明。

</div>

## 第十八章

[返回本章](18_hermitian_diffusions_and_dyson_coordinates.md)

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

$u_i^*E u_i=0$，一阶导都是零。小特征值的二阶导为 $2\cdot4/(1-4)=-8/3$，大特征值为 $8/3$。精确谱是 $(5\mp\sqrt{9+16s^2})/2$；用 $\sqrt{9+16s^2}=3+(8/3)s^2+O(s^4)$ 可看到两根的二阶系数依次是 $-4/3$、$4/3$，乘二即为所算导数。扰动虽然不改迹，却使间距开大。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

实情形对角方差率 $2/3$，非对角为 $1/3$。复情形对角方差率 $1/3$，而非对角每个实坐标为 $1/6$，总平方模方差率是 $1/6+1/6=1/3$。由（18.2），单个谱坐标的一阶项来自对角，故它的布朗方差不同；由二阶跨特征方向项，交叉漂移使用总平方模方差，故它相同。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

对 $\lambda_i^2$ 用 Itô，平方变差加 $2/(\beta n)$；成对的漂移和每对贡献 $2/n$，因为 $\lambda_i/(\lambda_i-\lambda_j)+\lambda_j/(\lambda_j-\lambda_i)=1$。所以总漂移为
$$
 (n-1)+2/\beta-\sum_i\lambda_i^2.
$$
平稳期望应为 $n-1+2/\beta$。从矩阵端，$\operatorname{tr}H^2=\sum_i H_{ii}^2+2\sum_{i<j}|H_{ij}|^2$，平稳对角之和期望 $2/\beta$，非对角项之和是 $2\binom n2/n=n-1$，核对相符。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

线性式（18.1）的积分解是 $e^{-t/2}H_0+\int_0^t e^{-(t-s)/2}\,dW_s$。每个独立实坐标的方差为其噪声方差率乘 $\int_0^t e^{-(t-s)}ds=1-e^{-t}$；不同坐标仍独立。若 $G$ 有相应的平稳矩阵律，则 $H_t\overset{\rm d}=e^{-t/2}H_0+\sqrt{1-e^{-t}}G$ 对每个固定 $t$ 成立。很短时间的方差从零线性增长，长期才到平稳值；此同律表示不说不同 $t$ 的噪声可以共用一个独立的固定矩阵 $G$ 作为整个过程。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

代换 $\lambda_1=c-g/2$、$\lambda_2=c+g/2$ 的绝对 Jacobian 为一，$g>0$。有 $\lambda_1^2+\lambda_2^2=2c^2+g^2/2$。在（18.4）取 $n=2$，密度拆成 $e^{-\beta c^2}$ 乘 $g^\beta e^{-\beta g^2/4}$，所以独立。前一项归一后方差为 $1/(2\beta)$；后一项就是所需未归一化的间距密度。

</div>

## 第十九章

[返回本章](19_dyson_noncollision_and_two_eigenvalue_gaps.md)

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

$b_1=-1-1/3=-4/3$、$b_2=1-1/2=1/2$、$b_3=1/3+1/2=5/6$。平方和为 $16/9+1/4+25/36=49/18$，和逐对平方的两倍 $2(1+1/9+1/4)=49/18$ 相符。另 $(-1)(-4/3)+0(1/2)+2(5/6)=3=\binom32$。这里若将三元交叉项都取绝对值，就会比实际的平方和多出不必要的部分。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

$\beta=1$ 时，$\int_0^\infty g e^{-g^2/4}\,dg=2$，所以密度为 $\tfrac12 g e^{-g^2/4}$。再乘一个 $g$ 积分、令 $g=2x$ 用高斯积分，得到均值 $\sqrt\pi$。$\beta=2$ 时，$\int_0^\infty g^2e^{-g^2/2}dg=\sqrt{\pi/2}$，密度为 $\sqrt{2/\pi}\,g^2e^{-g^2/2}$；再乘 $g$ 后积分得 $2\sqrt{2/\pi}$。径向坐标为 $U=\sqrt{\beta/2}\,g$，复情形无差别，实情形的实际间距比径向尺度多乘了 $\sqrt2$，所以不能直接把两个径向均值认作间距均值。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

初始间距为一、二、三，$G(\lambda_0)=\log6$；$C=3$，$K=3\log20+3/2$。于是从 $\epsilon<1$ 开始，间距在到时刻一和到空间边界以前先落到 $\epsilon$ 的概率至多
$$
 \frac{3\log20+3/2-\log6}{\log(20/\epsilon)}.
$$
令 $\epsilon$ 趋零，上界趋零。它排除了在给定时间和有界窗之前碰撞的事件；要排除任意有限时刻还需扩大空间边界并遍历时间上限。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

由指数因子在零处等于一、误差为 $O(g^2)$，对区间 $[0,\epsilon]$ 积分得到
$$
 P_{\beta=1}(g\le\epsilon)=\epsilon^2/4+O(\epsilon^4),
 \qquad
 P_{\beta=2}(g\le\epsilon)=\frac{\sqrt{2/\pi}}{3}\epsilon^3+O(\epsilon^5).
$$
它们都只是某一确定时刻的边缘概率。无穷多个时刻可能共享相关性的极端事件；即使每个固定时刻精确为零，也不能对不可数个时刻直接取概率加总。正文用停止前的路径超鞅上界避免了这一错误。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

把两条方程相加再除以二，斥力抵消，得到 $dc=(1/\sqrt{2\beta})\,dB_c-c\,dt/2$。从矩阵看，中心只由两个对角的和驱动；去迹矩阵由两个对角的差及所有非对角分量驱动。高斯噪声下和与差的协方差为零，且与其他条目独立，所以这些布朗驱动相互独立。初始矩阵确定，间距全过程由去迹矩阵决定，因而同中心过程独立。相同的回拉系数 $1/2$ 使中心平稳方差等于它的噪声方差率 $1/(2\beta)$。

</div>


## 第二十章

[返回本章](20_complex_ginibre_schur_and_circular_law.md)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

写 $z=re^{i\theta}$，角积分 $\int_0^{2\pi}e^{i(k-\ell)\theta}\,d\theta$ 当 $k\ne\ell$ 为零，当 $k=\ell$ 为 $2\pi$。同幂的径向积分为 $\int_0^\infty r^{2k+1}e^{-r^2}\,dr=k!/2$，故答案是 $\pi k!1_{\{k=\ell\}}$。对 $n=2$，$|z_1-z_2|^2=|z_1|^2+|z_2|^2-z_1\bar z_2-\bar z_1 z_2$。两交叉项分别在一个角上积分为零，余两项乘高斯权各积为 $\pi^2$，故归一化分母 $2\pi^2=2!\,(\pi\,0!)(\pi\,1!)$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

将 $n=2$ 代入（20.5），得面积密度 $\pi^{-1}e^{-|z|^2}(1+|z|^2)$。令 $s=R^2$，极坐标积分即 $\int_0^s e^{-u}(1+u)\,du=2-(2+s)e^{-s}$。在 $s=0$ 时为零，$s\to\infty$ 时趋二。这里 $K_2(z,z)$ 是全部点的一阶计数密度，不是某个随机标签的概率密度；若问单个标签落盘里的概率，才需要再除以二。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

在 $e^{tH}p_n$ 中高斯因子变成 $e^{-(1-t)\sum_j|z_j|^2}$。置 $w_j=\sqrt{1-t}\,z_j$，各面积因子共给 $(1-t)^{-n}$，每对的平方差给 $(1-t)^{-1}$，共 $n(n-1)/2$ 对。剩余积分恰回到归一化密度。写 $m=n(n+1)/2$，于是 $E e^{tH}=(1-t)^{-m}$。对数矩母函数 $-m\log(1-t)$ 在零的一、二阶导均为 $m$，故均值与方差都为 $n(n+1)/2$。推导用全部谱点的联合密度而不是单点独立性。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

若 $f=1_D$，给任何系数列 $v$，有 $v^* B_f v=\int_D|\sum_k v_k\psi_k(z)|^2\,d^2z$，在零与 $\|v\|^2$ 之间，因此所有特征值 $\alpha_k$ 都在 $[0,1]$。若 $N_D$ 是点数，在（20.3）取 $h=1+(u-1)1_D$，得到
$$
 E u^{N_D}=\det(I+(u-1)B_f)=\prod_k(1-\alpha_k+\alpha_k u).
$$
这与独立、分别以 $\alpha_k$ 为成功率的 Bernoulli 之和有相同概率生成式。那是单个总计数的分布表示；对原标签的联合指标，我们没有用过、也没推出独立性。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

用（20.5）缩放后的期望密度在固定有界环带内积分，支配收敛给极限为与单位盘交集的面积除以 $\pi$。它等于 $\min(b,1)^2-\min(a,1)^2$（若 $a\ge1$ 即为零）。方差由（20.4）对环带指示函数至多为 $n$，故比例的方差至多 $1/n$。于是比例依概率趋到该数，不需要用模糊边缘替代圆环指示。两条可能落在单位圆周上的边界都是面积零集，故没有额外质量。

</div>

## 第二十一章

[返回本章](21_ginibre_radial_gamma_and_edge_counts.md)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

令 $s=R^2$。两个变量的生存概率分别为 $e^{-s}$ 和 $e^{-s}(1+s)$。故两个都在盘内的概率是
$$
 \Pr(\mathcal R_2\le R)=(1-e^{-s})[1-e^{-s}(1+s)],
$$
而两个都在盘外的概率为 $(1+s)e^{-2s}$。当 $R\downarrow0$，前者为零，后者为一。两者不是互补事件：还有恰好一个点在盘里，补集必须加上这部分。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

用 $\varphi'(u)=-u\varphi(u)$ 及 $\Phi'=\varphi$，求导得 $C'(t)=-4t\varphi(2t)-2\Phi(-2t)+4t\varphi(2t)=-2\Phi(-2t)$。也可在有限 $n$ 直接给外侧期望的积分求导：每把半径增 $dt$，少去的面积约为周长 $2\pi(\sqrt n+t)$ 乘 $dt$，故导数为 $-2\pi(\sqrt n+t)K_n(\sqrt n+t,\sqrt n+t)$。除以 $\sqrt n$ 后取点态边缘密度极限正是 $-2\Phi(-2t)$。这是对比两个已有极限，不是一般地把极限和求导交换。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

设 $p_k=P(Y_k\le s)=P(\operatorname{Pois}(s)\ge k)$。因整数变量的尾和等于期望，有 $\sum_{k\ge1}p_k=s<\infty$，且每项严格小于一。于是 $\prod_{k\ge1}(1-p_k)>0$：有限前缀各为正，尾端因 $p_k\to0$ 而有 $-\log(1-p_k)\le2p_k$ 可和。这正是空洞概率的极限。固定的未缩放圆盘上，单点密度按（20.5）趋向 $1/\pi$；期望非零不排斥一个正概率的空洞事件，其圆盘面积并未随 $n$ 放大。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

令 $F_k$ 为 $Y_k$ 分布函数。第 $k$ 个变量落在两块内的指标不能同时为一，其协方差为 $-F_k(a)[F_k(b)-F_k(a)]$。不同 $k$ 之间的项才相互独立，所以两点数的协方差为
$$
 -\sum_{k=1}^nF_k(a)[F_k(b)-F_k(a)]<0
$$
（$n\ge1$ 时每项严格负）。独立性是各形状变量之间，而两个区域对同一个变量是互斥分类。若将方差直接按独立区域相加，会漏掉这里的负交叉项。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

对任意有理 $0<\delta<1$，式（21.4）的右侧对 $n$ 可和，Borel–Cantelli 第一引理不要求各阶矩阵独立。于是最终都不再偏离超过 $\delta$；取可数个趋零的有理 $\delta$，得几乎处处比值收敛。另一方面，对任何固定实数 $t$，命题 21.4 给 $\Pr(\mathcal R_n-\sqrt n>t)\to1$，即差值向正无穷依概率发散。比值收敛只约束差值除以 $\sqrt n$；差值变大但更慢，完全可以同时成立。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

两个位置不同，故期望乘开，得 $(2!\,n^{-2})(1!\,n^{-1})=2n^{-3}$。在有向边配对里，第一位置两份共轭因子有两种匹配，另一位置仅一种，共两种。若两个位置改成同一位置，则成为该项的六次绝对矩，期望是 $3!\,n^{-3}=6n^{-3}$；这时三份同位置的边可以任意配。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

迹的一次幂是 $n$ 个相互独立对角元之和。各项的实、虚部分别独立，且各有方差 $1/(2n)$，总和的实、虚部仍独立正态，方差都为 $1/2$。所以是方差参数一的圆对称复 Gaussian。用公式核对四次绝对矩：两侧的长度表都是 $(1,1)$，有 $m=2$、$\alpha=\beta=1$，两个 $\sigma$ 都给两个自由标签，故矩恰为 $2$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

两边各有一个三循环，取 $\alpha=\beta=(123)$。六个置换中，恰有三个在 $\alpha$ 的中心化子中（任意选 $1$ 的像便确定与 $\alpha$ 可交换的整个置换），给三份 $1$。其余三个把 $\alpha$ 共轭为另一个三循环 $\alpha^{-1}$，于是 $\alpha^{-1}\sigma^{-1}\beta\sigma=\alpha^{-2}$ 仍是三循环，只留一个自由标签。因此
$$
 \mathbb E|T_{n,3}|^2=3+\frac3{n^2}.
$$
这也在 $n=1$ 时给出复 Gaussian 单变量的六次绝对矩 $6$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

同循环长度多重集意味着 $\alpha$ 和 $\beta$ 共轭，符号相同。所以 $\gamma=\alpha^{-1}\sigma^{-1}\beta\sigma$ 的符号为正。任一置换的符号等于 $(-1)^{m-c(\gamma)}$，因为长为 $k$ 的循环是 $k-1$ 个换位的积。因此 $m-c(\gamma)$ 为偶数。若不是首项，$\gamma\ne1$，所以该数至少为二。每个非首项至多 $n^{-2}$，共至多 $m!$ 项，故固定长度表的总误差为 $O(n^{-2})$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

由推论 22.3，向量 $(T_{n,1},T_{n,2})$ 收敛到独立的 $Z_1,Z_2$，方差参数分别为一、二。按连续映射，所求极限是 $aZ_1+bZ_2$。它是圆对称复 Gaussian，方差参数为 $|a|^2+2|b|^2$：乘复系数只给实平面上的旋转与尺度变化，而独立的两个分量协方差相加。它的实部与虚部独立，方差各为 $(|a|^2+2|b|^2)/2$。两系数都为零时按退化分布理解。

</div>

[返回第二十二章习题](22_ginibre_trace_wick_cycles_and_joint_gaussians.md#习题)

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

由 $\mathbb EX=1,\mathbb EX^2=2$ 得 $\mathbb E(X-1)^2=1$。展开四次，得到
$$
 \mathbb E(X-1)^4=24-4\cdot6+6\cdot2-4+1=9.
$$
将 $Y_k-k$ 写成 $k$ 个独立的这种中心变量之和。展开四次时单个变量的一次幂会把一项的期望变成零，余下 $k$ 个纯四次类型和 $\binom k2$ 个两变量各平方的类型。后者各有六种放置方式，故第四矩为 $9k+6\binom k2=3k^2+6k$，除以 $n^4$ 即得 $\mathbb E\Delta_{n,k}^4$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

独立的同率 Gamma 相加时形状参数相加，可直接用指数变量之和理解。因此 $\sum_{k=1}^n Y_k\sim\operatorname{Gamma}(n(n+1)/2,1)$，除以 $n$ 后的 $S_n(g)$ 的率为 $n$，形状不变。均值为 $(n+1)/2$，方差为 $(n+1)/(2n)$。定理 23.1 给以精确均值为中心的 $\mathcal N(0,1/2)$ 极限；只减 $n/2$ 则再加上常数 $1/2$，故极限为 $\mathcal N(1/2,1/2)$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

率一形状 $k$ 的 Gamma 变量满足 $\mathbb E Y_k^j=k(k+1)\cdots(k+j-1)$，由积分分部得到。因此
$$
 \mathbb ES_n(g)=\frac1{n^2}\sum_{k=1}^n k(k+1)
       =\frac{(n+1)(n+2)}{3n}=\frac n3+1+\frac{2}{3n}.
$$
各 $Y_k$ 独立，故方差为
$$
 \frac1{n^4}\sum_{k=1}^n
       \left[k(k+1)(k+2)(k+3)-k^2(k+1)^2\right]
  =\frac1{n^4}\sum_{k=1}^n (4k^3+10k^2+6k)
  \longrightarrow 1.
$$
极限也等于 $\int_0^1 4t^3\,dt$；均值常数项 $1$ 恰是 $g'(1)/2$。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

只有同一个 $Y_k$ 的交叉项留下，单项 $\operatorname{Cov}(Y_k,Y_k^2)=k(k+1)(k+2)-k^2(k+1)=2k(k+1)$。所以
$$
 \operatorname{Cov}(S_n(g),S_n(h))
   =\frac{2}{n^3}\sum_{k=1}^n k(k+1)
   =\frac{2(n+1)(n+2)}{3n^2}\longrightarrow\frac23.
$$
联合极限定理给出的交叉协方差是 $\int_0^1 t\cdot1\cdot 2t\,dt=2/3$，一致。这两个读数来自同一列半径，不能把它们当成用两列独立 Gamma 做出的统计。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

这里 $g'(1)=0$，故命题 23.2 给 $\mathbb ES_n(g)=n\int_0^1(t-1)^2\,dt+o(1)=n/3+o(1)$。方差极限却是
$$
 V_g=4\int_0^1 t(t-1)^2\,dt
     =4\bigl(\tfrac14-\tfrac23+\tfrac12\bigr)=\tfrac13 .
$$
因此 $S_n(g)-n/3$ 趋于 $\mathcal N(0,1/3)$。均值中常数偏差只读边界导数，方差读整个半径区间内的平方梯度；边界导数为零并不要求区间内处处为零。

</div>

[返回第二十三章习题](23_ginibre_smooth_radial_statistics_and_centering.md#习题)

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

$r_{11}^2\sim\chi^2_4$、$r_{22}^2\sim\chi^2_3$、$r_{12}\sim N(0,1)$，三者独立。行列式是前两个平方长度的乘积，所以一阶矩为 $4\cdot3=12$。自由度为 $\nu$ 的卡方分布二阶矩为 $\nu(\nu+2)$（由 Gamma 矩公式或均值方差），故二阶行列式矩为 $(4\cdot6)(3\cdot5)=360$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

现在两个独立对角平方为 $\operatorname{Gamma}(4,1)$、$\operatorname{Gamma}(3,1)$，严格上三角元素为标准复高斯。形状 $\nu$、尺度一的 Gamma 均值为 $\nu$、二阶矩为 $\nu(\nu+1)$。故行列式一阶矩仍为十二，二阶矩为 $(4\cdot5)(3\cdot4)=240$，小于实情形的三百六十。相同尺度下对角平方的均值相同但变异不同，正是该差别的来源。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

按 $(a,b,c)$ 为输入、$(W_{11},W_{12},W_{22})=(a^2,ab,b^2+c^2)$ 为输出，Jacobian 矩阵为
$$
 \begin{pmatrix}2a&0&0\\b&a&0\\0&2b&2c\end{pmatrix}.
$$
它为下三角，行列式 $4a^2c$ 严格正。这与一般公式 $2^2r_{11}^2r_{22}=4a^2c$ 完全吻合。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

$m=n+1$ 时实情形的阈值 $m>n+1$ 不满足，故逆矩阵迹期望发散；复情形满足 $m>n$，由定理 24.5 得 $\mathbb EW^{-1}=I/(m-n)=I$，迹期望为 $n$。归一化矩阵的逆是 $(W/m)^{-1}=mW^{-1}$，故实情形仍发散，复情形平均迹为 $mn$。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

复情形的形状 $\nu_j=n-j+1$ 最小为一，因此有限负矩需要 $s>-1$。取 $s=-1/2$ 合法，有
$$
 \mathbb E(\det W)^{-1/2}
  =\prod_{j=1}^n\frac{\Gamma(n-j+1/2)}{\Gamma(n-j+1)}.
$$
当 $s=-1$ 时，末对角平方为 $\operatorname{Gamma}(1,1)$，其负一阶矩在零点像 $\int_0^1t^{-1}dt$ 一样发散；由独立正因子的乘积期望发散性，整个行列式负一阶矩也发散。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

此时 $\alpha=m-1$，Vandermonde 空乘积为一，(25.4) 给 $Z_{1,\alpha}=\Gamma(m)$。唯一特征值的密度为 $x^{m-1}e^{-x}/\Gamma(m)$，即 $\operatorname{Gamma}(m,1)$。它实际上是唯一列的 $m$ 个独立标准复高斯模平方之和，由上一章 Bartlett 分解正给这一 Gamma 分布。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

$\alpha=0$，首两个 Laguerre 多项式是 $P_0=1$、$P_1=x-1$，范数 $h_0=h_1=1$。归一化常数 $Z_{2,0}=2$，所以无序联合密度为 $\frac12 e^{-(x+y)}(y-x)^2$（$x,y>0$）。谱强度为
$$
 K_{2,0}(x,x)=e^{-x}(1+(x-1)^2).
$$
积分其中两项，第一项为一，第二项由 $P_1$ 范数也为一，故总和二。不是归一化为一的单个随机标号特征值密度。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

由 (25.8)，未归一化的 $\Lambda$ 尾概率是 $e^{-5t}$。故 $\Pr(\Lambda>1/5)=e^{-1}$，其均值是 $\int_0^\infty e^{-5t}dt=1/5$。归一化矩阵的最小值为 $\Lambda/5$，均值 $1/25$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

由 (25.10)，尾概率 $Q(t)=e^{-2t}(1+2t+t^2/2)$。其密度为
$$
 -Q'(t)=e^{-2t}(3t+t^2)
 \quad(t>0).
$$
又由尾积分等于非负变量的均值，
$$
 \mathbb E\Lambda=\int_0^\infty Q(t)\,dt
 =\tfrac12+2\cdot\tfrac14+\tfrac12\cdot\tfrac{2!}{2^3}
 =\tfrac98.
$$
密度非负、尾概率从一降至零，确实对应概率分布。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

(25.9) 在 $z=0$ 给 $(-1)^n\mathbb E\det W=P_n^{(\alpha)}(0)$。在 Rodrigues 公式 (25.2) 的 Leibniz 展开中，要求最终乘 $x^{-\alpha}$ 后为常数，必须把全部 $n$ 次导数落在 $x^{n+\alpha}$，所得为 $\frac{(n+\alpha)!}{\alpha!}$。因此 $P_n^{(\alpha)}(0)=(-1)^n\Gamma(n+\alpha+1)/\Gamma(\alpha+1)$，行列式均值为 $\Gamma(m+1)/\Gamma(m-n+1)$。上一章式 (24.4) 取 $s=1$，得到 $\prod_{j=1}^n \Gamma(\nu_j+1)/\Gamma(\nu_j)=\prod_{j=1}^n(m-j+1)=m!/(m-n)!$，两条路线完全一致。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

复情形 $\kappa=1$，两形状为 2、1。Gamma 递推对数求导得 $\psi(2)=\psi(1)+1$，再求导得 $\psi_1(2)=\psi_1(1)-1$。故均值为 $1-2\gamma-2\log2$，方差为 $2\psi_1(1)-1=\pi^2/3-1$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

$1-c=1/4$，所以方差极限为 $\kappa^{-1}\log4$。实情形为 $2\log4$，复情形为 $\log4$。复高斯的单个平方长度对应的 Gamma 形状加倍，按（26.5）其对数方差首项减半；若使用同一个尺度，其中一个标准化后方差就不会是一。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

若将给出的对数矩母函数记为 $K(t)$，则四阶以内 $e^{K(t)}=1+K(t)+K(t)^2/2+o(t^4)$。$t^4$ 项系数是 $\kappa_4/24+\kappa_2^2/8$；乘 $4!$ 即 $\kappa_4+3\kappa_2^2$。对中心化 $\log G_j$，由对数 Gamma 比值的导数知 $\kappa_2=\psi_1(a_j),\kappa_4=\psi_3(a_j)$，代入即得。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

实方阵的形状从 $1/2$ 到 $m/2$，由（26.5）可得 $0\le v_{m,m}-2\sum_{r=1}^m r^{-1}\le4\sum_{r=1}^m r^{-2}$，后者有界，而调和数除以 $\log m$ 趋一。四阶中心矩总和是 $O(\sum r^{-2})=O(1)$，分母 $v_{m,m}^2$ 却按 $\log^2m$ 增长，所以比值趋零。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

此时 $m-j+1=m+O(1)$ 对有限个 $j$ 一致，$\psi_1(a_j)=1/(\kappa m)+O(m^{-2})$。故 $v_{m,n}=n/(\kappa m)+O(m^{-2})$。中心误差的平方期望正是这方差，趋零，所以未标准化的中心误差在均方意义下消失。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

当 $n=1$，实情形的 $\mu_{m,1}=\psi(m/2)-\log(m/2)$，故 $\widehat\theta=\log\widehat\Sigma-\psi(m/2)+\log(m/2)$。样本平方和除以总体方差服从 $\chi_m^2=2\operatorname{Gamma}(m/2,1)$，再除 $m$，对数偏差恰为 $\mathbb E\log G-\log(m/2)$，与式子一致。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

$a_0=(20-10+1)/2=11/2$，$x=\log(2/0.05)=\log40$。区间左端从 $\widehat\theta$ 往左移动 $\sqrt{2v\log40}$，右端向右移动 $\sqrt{2v\log40}+(2/11)\log40$。较长的是区间右端，因为很负的误差意味着真实量在估计值右侧。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

负阶矩的积分在零附近与 $\int_0^1 z^{a-t-1}dz$ 同阶；若 $t\ge a$，指数不大于 $-1$，积分发散。$-D$ 的矩母函数是各中心化 $-\log G_j$ 的乘积；至少一项的形状是 $a_0$，故 $t\ge a_0$ 时整个期望发散，不可能由对所有正 $t$ 都有限的二次指数控制。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

中心化行自由度为 $m'=9$，因此先以 $m'=9,n=4$ 算（26.2）的 $\mu_{9,4}$。若仍按 10 除，协方差相对按 9 除多一个因子 $9/10$，对数行列式多一项 $4\log(9/10)$，所以要扣掉的总偏差是 $\mu_{9,4}+4\log(9/10)$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

将读数矩阵 $X$ 乘 $\sqrt b$，样本、总体协方差都乘 $b$，各自对数行列式都增加 $n\log b$。精确偏差 $\mu_{m,n}$ 不变，故 $\widehat\theta$、$\theta$ 同时平移这一量，枢轴 $D$ 不变。精确分位数及保守误差界仍用原本的参数，区间只作平移，宽度不改。

</div>


## 第二十八章　Haar 基对角元的精确二阶矩

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

均值为 4，中心化特征值为 $-3,0,3$，故 $s^2=18$。复情形 $\alpha=1,n=3$，方差为 $18/[3(3+1)]=3/2$，而不同列协方差为 $-(3/2)/(3-1)=-3/4$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

平均特征值为 $1/2$，四个中心化特征值的平方和为 1。实情形给 $V=1/[4(4/2+1)]=1/12$，不同列协方差为 $-1/36$。若误用复方向，得到 $1/[4(4+1)]=1/20$，会把实方向的读数变异低估。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

方差比为（28.4）的额外因子 $(n-k)/(n-1)=(5-2)/(5-1)=3/4$。若 $k=5$，取整个正交基，读数之和准确等于迹，方差比为零。独立的五方向不满足这个恒等式，仍有正方差。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

（28.3）表明 $V=0$ 等价于所有特征值均等于 $\bar\lambda$，而实对称或 Hermitian 矩阵可正交或酉对角化，故等价于 $A=\bar\lambda I$。任一单位方向上 $q^*Aq=\bar\lambda$，乘以 $n$ 就精确得到迹，不需要再用多个读数消除误差。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

前 $r$ 项特征值为 1，其余为 0。于是 $D_i$ 是两组独立 Gamma 总和中第一组占全部的比例，两组形状为 $r\alpha$ 和 $(n-r)\alpha$，速率相同。按比例与总和变元，得到 $\operatorname{Beta}(r\alpha,(n-r)\alpha)$。均值为 $r/n$，方差为 $r(n-r)/[n^2(n\alpha+1)]$。因为 $s^2=r-r^2/n$，这和（28.3）相同。

</div>

## 第二十九章　单列高斯极限与尖峰

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

均值是零，中心化特征值仍为 $\pm2$，故 $s_n=2\sqrt n$，而最大差之比为 $1/\sqrt n\to0$。因此 $(\sqrt{n\alpha}/2)D_n\Rightarrow N(0,1)$，实或复的区别保留在尺度中的 $\alpha$。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

复权重中 $\alpha=1$，且 $D_n=G_1/\sum_jG_j$，所以 $nD_n\Rightarrow G_1$，其中 $G_1$ 为速率 1 的指数变量。中心化极限 $G_1-1$ 只支持在 $[-1,\infty)$，不像正态在整个实线上都有正密度。等维数增长并没有冲淡单个坐标。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

令 $p_n=r_n/n$。中心化特征值是 $1-p_n$ 与 $-p_n$，故最大绝对值至多 1，且 $s_n^2=r_n(n-r_n)/n\ge\frac12\min(r_n,n-r_n)\to\infty$，满足（29.2）。若秩固定，$D_n$ 是前 $r$ 个 Gamma 变量之和除以总和，而总和除以 $n$ 趋于 $\alpha$。故 $nD_n\Rightarrow G/\alpha$，其中 $G\sim\operatorname{Gamma}(r\alpha,1)$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

这里 $\alpha=1,\vartheta=1-(1/2)^2=3/4$。极限为 $(E-1)/2+(\sqrt3/2)Z$，其中 $E$ 为单位指数变量、$Z$ 为标准正态，二者独立。两项均值都为零，方差分别为 $1/4,3/4$，和为 1。虽然二阶量与标准正态相同，第一部分仍保留了非正态成分。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

$\bar\lambda_n=0,s_n=\sqrt2$，所以标准化读数 $nD_n/\sqrt2$ 的极限是 $(E_1-E_2)/\sqrt2$，其中 $E_1,E_2$ 独立单位指数。用 $\mathbb EE^k=k!$，有
$$
 \mathbb E(E_1-E_2)^4
 =24+24-4\cdot6-4\cdot6+6\cdot2\cdot2=24.
$$
除以 $(\sqrt2)^4=4$ 后得 6，而单位正态第四矩为 3。符号相反的尖峰使极限对称，却没有把它变成正态。

</div>


## 第三十章　删去一个随机方向，特征值怎样落进原来的间隙

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

$\mu$ 在 $(\lambda_1,\lambda_2)$ 均匀，故均值 $(\lambda_1+\lambda_2)/2$，方差 $(\lambda_2-\lambda_1)^2/12$。从迹看，$\mu=\lambda_1+\lambda_2-W_1\lambda_1-(1-W_1)\lambda_2=\lambda_1+W_1(\lambda_2-\lambda_1)$，也给出一样的两阶矩，因为 $W_1$ 均匀于 $(0,1)$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

固定旧谱后，$W_1=(2+\mu_1)(2+\mu_2)/10$，$W_2=-\mu_1\mu_2/6$。在 $(-1,1)$ 处，导数阵第一行为 $(3/10,1/10)$、第二行为 $(-1/6,1/6)$，行列式为 $1/15$。单纯形坐标密度为 $2!$，压缩谱密度为 $2/15$，也等于 $2!\cdot2/30$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

密度为 $v-u$，其中 $-1<u<0<v<1$。所以 $\mathbb E v=\int_0^1 v(v+1/2)\,dv=7/12$，由反号对称 $\mathbb E u=-7/12$。另一方面 $\mathbb EW_i=1/3$，故 $\mathbb E q(z)=p'(z)/3=z^2-1/3$，根为 $\pm1/\sqrt3$。它们不是 $\pm7/12$，取根与取平均不交换。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

依然可用余子式公式，但把重谱子空间的权重先合并。设 $W$ 为 $a$ 的二维特征空间中方向的平方投影长度，则 $q/p=W/(z-a)+(1-W)/(z-b)$。相乘得 $q(z)=(z-a)(z-b)[z-(Wb+(1-W)a)]$，所以固定留下 $a,b$。$W$ 是两组独立形状二、同尺度伽马变量中第一组所占的比例，密度 $6w(1-w)$（可用和及比例换元）。第三点在 $(a,b)$ 的密度为 $6(x-a)(b-x)/(b-a)^3$。原严格交错密度中的分母在重谱处为零，不可直接代入。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

用特征基转到 $v=(\cos T,\sin T)$，$T$ 均匀于 $[0,2\pi)$。$W_1=\cos^2T$ 在 $(0,1)$ 的密度为 $1/(\pi\sqrt{w(1-w)})$：每个 $w$ 有四个原像，导数绝对值皆为 $2\sqrt{w(1-w)}$。剩下的特征值 $\mu=\lambda_1+W_1(\lambda_2-\lambda_1)$，密度为 $1/[\pi\sqrt{(x-\lambda_1)(\lambda_2-x)}]$。它靠近端点时增长，而复球面给均匀密度。

</div>

## 第三十一章　一层层删去方向：交错谱三角形何时均匀

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

同时对每个自由坐标作 $x\mapsto b+cx$，严格交错关系完全保留。自由坐标共有 $d(d-1)/2$ 个，体积乘 $c^{d(d-1)/2}$。体积公式中只有 $\Delta$ 变，每个顶谱间距乘 $c$，共 $d(d-1)/2$ 个间距，所以同样得到该比值。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

$x$ 的边缘密度为 $(1-|x|)\mathbf1\{|x|<1\}$，均值零，方差 $2\int_0^1 x^2(1-x)\,dx=1/6$。条件于 $u<0<v$ 时 $x$ 在 $(u,v)$ 均匀，故正号概率为 $v/(v-u)$。乘以 $(u,v)$ 的边缘密度 $v-u$ 后积分得 $\int_{-1}^0\int_0^1 v\,dv\,du=1/2$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

给定当前升序谱 $\nu_1,\ldots,\nu_k$，$S_{k-1}=S_k-\sum_iW_i\nu_i$，其中 $W$ 均匀于维数 $k-1$ 的单纯形。其均值为 $1/k$，故 $\mathbb E[S_{k-1}/(k-1)\mid\text{已见各层}]=S_k/k$。用单纯形积分 $\mathbb EW_i^2=2/[k(k+1)]$、$\mathbb EW_iW_j=1/[k(k+1)]$（$i\ne j$；也可由指数变量换元和其前两矩求得），删去方向二次型的方差为 $[k\sum_i\nu_i^2-(\sum_i\nu_i)^2]/[k^2(k+1)]$。除以 $(k-1)^2$ 即为下一层标准化迹的条件方差。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

给定顶谱的子行密度归一，顺序交换积分得 $Z_d=(d-1)!\int\Delta(\mu) I(\mu)\,d\mu=(d-1)!\sqrt{2\pi}\,Z_{d-1}$，从 $Z_1=\sqrt{2\pi}$ 递推为 $(2\pi)^{d/2}\prod_{j=1}^{d-1}j!$。对称被积函数把同一质量分到 $d!$ 个有序区域，碰撞边界为零测，故全空间积分乘 $d!$。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

令 $\lambda_i=\sigma t_i,\ \mu_i=\sigma y_i$。左侧积分的 Vandermonde 和 $d$ 个微分给出 $\sigma^{d(d-1)/2+d}I(y)$。右侧 $I(y)$ 中的 $\Delta(y)$ 换成 $\sigma^{-(d-1)(d-2)/2}\Delta(\mu)$，因此 $I_\sigma(\mu)=\sqrt{2\pi}\,\sigma^{2d-1}\Delta(\mu)\prod_i w_\sigma(\mu_i)$。再乘压缩公式剩下的 $\Delta(\mu)$，归一后仍得到相同尺度 $\sigma$ 的 $d-1$ 维高斯有序谱律。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

积分为
$$
 \frac{e^{a_2(b_1+b_2)}}{b_2-b_1}\,
 \frac{e^{(a_1-a_2)b_2}-e^{(a_1-a_2)b_1}}{a_1-a_2}
 =
 \frac{e^{a_1 b_1+a_2 b_2}-e^{a_1 b_2+a_2 b_1}}{(a_2-a_1)(b_2-b_1)}.
$$
给对称谱，分子为 $e^{2\alpha\beta}-e^{-2\alpha\beta}$、分母为 $4\alpha\beta$，即所求。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

把 $A$ 换成 $A+cI$ 会给迹增加 $c\operatorname{Tr} B$，即确定平移。迹循环给 $\operatorname{Tr}(AUBU^*)=\operatorname{Tr}(BU^*AU)$，而 $U^*$ 也是 Haar，于是可对换。行列式中平移等于把第 $j$ 列乘 $e^{c b_j}$，分母差值不变；对换是矩阵转置并交换两个 Vandermonde，商不变。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

两条谱的 Vandermonde 都是二，常数 $1!2!=2$。矩阵为
$$
 \begin{pmatrix}e&1&e^{-1}\\1&1&1\\e^{-1}&1&e\end{pmatrix},
$$
所以积分是 $\frac12(e-e^{-1})(e+e^{-1}-2)$。迹的平均值是零，因为每条谱的迹都为零且平均共轭矩阵为标量矩阵。迹在恒等旋转与交换第一、第三轴时分别取到不同的值，连续性及 Haar 测度对非空开集给正质量推出它不是常数；指数严格凸，因此平均指数严格大于一。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

对固定 $V$，用 $\operatorname{diag}(V,1)$ 共轭整体矩阵仍符合原律，$C_0$ 变为 $VC_0V^*$，$\mu$ 不变。故每个 $V$ 的相关期望和原本相等，再对 Haar $V$ 积分得等式。给定 $C_0=Q\operatorname{diag}(\mu)Q^*$ 时，把 $VQ$ 当作积分变量，Haar 右不变性消掉固定的 $Q$，于是内层只依赖 $\mu$。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

$E[UBU^*]$ 与所有固定酉矩阵交换。先取对角相位表明期望矩阵对角，再取置换表明其对角元相同，最后由迹给它等于 $(\sum b_j/n)I$。因此 $EZ=(\sum a_i)(\sum b_j)/n$，又 $Z$ 有界，故
$$
 \mathcal I_n(ta,b)=1+t\,\frac{(\sum a_i)(\sum b_j)}{n}+O(t^2).
$$
分母在 $t=0$ 含重根零因子，但积分的左式连续，行列式商的连续值必须为一。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

令 $s_1=\sum b_j,s_2=\sum b_j^2$。$h_1=s_1$、$2h_2=s_1^2+s_2$，所以 $EY=s_1/n$，$EY^2=(s_1^2+s_2)/[n(n+1)]$。相减得
$$
 \operatorname{Var}(Y)=
 \frac{s_2/n-(s_1/n)^2}{n+1}.
$$

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

三个分母为 $2,-1,2$，于是 $Ee^{tY}=2(\cosh t-1)/t^2$，在零点取一。密度对称，其矩母函数为 $2\int_0^1(1-y)\cosh(ty)\,dy$，一次分部积分即得同样的值。两个随机量都局限在 $[-1,1]$，矩母函数相同意味着所有矩相同；多项式在紧区间稠密，从而分布相同。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

第 $j$ 列按序为 $(e^{cb_j},b_j e^{cb_j},e^{db_j},b_j e^{db_j})^\top$；交簇因子 $(d-c)^{2\cdot2}$。如果两簇合成同一个 $c$，所有四个对角元一样，积分是 $e^{c\sum b_j}$。原商此时分子和交簇因子都消失，必须重新作四重根合流或由积分定义取连续极限。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

Beta$(r,n-r)$ 的均值为 $r/n$，方差 $r(n-r)/[n^2(n+1)]$。写 $Y=(E_1+\cdots+E_r)/(E_1+\cdots+E_n)$，分母除以 $n$ 由大数律趋于一，固定长度的分子是形状 $r$、速率一的 Gamma。Slutsky 给 $nY$ 收敛到这个 Gamma 律；无需假设分子和未归一化的总和独立。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

所有 $b$ 互异时，最大指数 $e^{t b_n}$ 正系数 $1/\prod_{k<n}(b_n-b_k)$ 唯一，其他项除以它指数趋零。因此
$$
 Ee^{tY}\sim
 \frac{(n-1)!e^{t b_n}}{t^{n-1}\prod_{k<n}(b_n-b_k)}.
$$
两层谱中最大值重数 $r$ 时，主指数仍是 $e^{t b_+}$，但幂从 $t^{-(n-1)}$ 改为 $t^{-(n-r)}$；落在顶端附近只需把权重从 $n-r$ 个低谱方向移走。这不能通过把重复值塞进互异谱的各个分式来计算。

</div>


## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

令 $B=AM$，在复平面上对 $M$ 的 Jacobian 为 $|A|^2$。积去 $A$ 得 $\pi^{-2}\int_{\mathbb C}|a|^2e^{-(1+|z|^2)|a|^2}d^2a=\pi^{-1}(1+|z|^2)^{-2}$。因此平方模的密度是 $(1+u)^{-2}$、$u>0$，上尾为 $1/(1+u)$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

写 $T=\begin{pmatrix}z_1&v\\0&z_2\end{pmatrix}$。$I+TT^*$ 的行列式为
$(1+|z_1|^2)(1+|z_2|^2)+|v|^2$。
对 $v\in\mathbb C$ 积分其 $-4$ 次方。令 $c=(1+|z_1|^2)(1+|z_2|^2)$，得到 $\pi\int_0^\infty(c+s)^{-4}ds=\pi c^{-3}/3$。两个权重都为各自的 $(1+|z_i|^2)^{-3}$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

由 $u=v/(1-v)$、$du=(1-v)^{-2}dv$，被积函数化为 $v^j(1-v)^{n-1-j}$，故 $h_j=\pi B(j+1,n-j)=\pi j!(n-1-j)!/n!$。当 $j=n$，指数 $n-1-j=-1$，在 $v=1$ 附近积分发散。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

极坐标代入 $u=|z|^2$ 后，有 $\int K_n(z,z)d^2z=n\int_0^\infty(1+u)^{-2}\,du=n$。一个均匀标签的平方模具有密度 $(1+u)^{-2}$；其均值积分 $\int_0^\infty u(1+u)^{-2}\,du$ 对数发散。这与球面一点密度均匀不矛盾：到投影极点的任意小邻域在平面都可对应很大的 $|z|$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

面积坐标按 $1/n$ 缩放，所以新核须乘 $1/n$。定点 $u,v$ 下，分子的 $(1+u\bar v/n)^{n-1}$ 趋 $e^{u\bar v}$，分母两项趋于 $e^{|u|^2/2}$ 与 $e^{|v|^2/2}$，余下系数为 $1/\pi$；三项组合即所求。这个局部结论并未把整个平面上的宏观权重替换成 Ginibre 高斯权重。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

代入 $p(z)$ 得
$p(z)\cdot p(w)=[4\Re(z\bar w)+(|z|^2-1)(|w|^2-1)]/[(1+|z|^2)(1+|w|^2)]$。将其用于 $\|p-q\|^2=2-2p\cdot q$，即可化为 $4|z-w|^2/[(1+|z|^2)(1+|w|^2)]$。面积替换为每个点补回权重 $(1+|z|^2)^2$，剩余分母次数 $n-1$；每点参与正好 $n-1$ 对弦长，故全部抵消。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

两个成功率为 $1-(1-b)^2=3/4$ 和 $b^2=1/4$。因此 $P(N_b=0)=3/16$、$P(N_b=1)=10/16$、$P(N_b=2)=3/16$。均值为 1，方差为 $3/8$；独立均匀点的概率为 $(1/4,1/2,1/4)$，方差为 $1/2$，排斥使计数更集中。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

$p\cdot q=\cos\theta$，故 $(1+p\cdot q)/2=1-\theta^2/4+O(\theta^4)$。固定 $n$ 展开 $(n-1)$ 次幂，得 $\rho_2(p,q)=\frac{n^2(n-1)}4\,\theta^2+O_n(\theta^4)$，是小夹角的二次排斥。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

由（35.2）把中心化计数视为独立的 $I_j-EI_j$ 的和，每项绝对值不超过 1。总方差由（35.3）发散，因此除以其平方根后，最大绝对值趋零，Lindeberg 条件对每个固定阈值最终给零贡献。再用独立三角数组的中心极限定理，得到标准正态极限。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

由二项 Poisson 极限，$(U_n,V_n)$ 联合趋于两个独立 $\operatorname{Pois}(a)$。$\sup_n E|U_n-V_n|^2=\sup_n2nb_n(1-b_n)\le2a$，所以绝对值一致可积，期望趋于相应 Poisson 差的绝对矩。方差因此趋于有限常数，此时 $nb_n$ 不再趋于无穷，不能沿用（35.3）由二项差正态化得来的固定面积近似。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

$A,B$ 分别是 $\operatorname{Gamma}(r,1)$ 与 $\operatorname{Gamma}(s,1)$。令 $A=tc,B=t(1-c)$，标量 Jacobian 为 $t$，联合密度正比于 $t^{r+s-1}e^{-t}c^{r-1}(1-c)^{s-1}$，所以 $T$ 为 $\operatorname{Gamma}(r+s,1)$，$C$ 为 $\operatorname{Beta}(r,s)$，二者独立。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

平均行列式是两个 Beta 均值的积 $(2/5)(1/4)=1/10$，平均迹是 $2(2/5)=4/5$。其一半再平方为 $4/25$，不是 $1/10$。平均的谱值平方，不能代替两个相关广义根乘积的平均。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

实对角因子依次是 $2,3,5$；复非对角每一对的二维实 Jacobian 为 $2\cdot3=6$、$2\cdot5=10$、$3\cdot5=15$。总积 $(2\cdot3\cdot5)\cdot6\cdot10\cdot15=30^3=27000$，正是 $(\det T)^p$。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

交换分子角色，$\det(I-C)$ 分布为 $\operatorname{Beta}(3,4)$ 与 $\operatorname{Beta}(2,4)$ 两独立变量之积。平均为 $(3/7)(2/6)=1/7$。交换 $G,H$ 实际使比例变为 $T^{-1/2}BT^{-1/2}=I-C$，总散布未变，新比例正取这一行列式。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

堆叠矩阵有七个独立复高斯行、五列，几乎必然满列秩，故 $T>0$。$C$ 与 $A$ 秩相同，为三，给两个零根；$I-C$ 与 $B$ 同秩为四，给一个一根；余下两个严格介于零一之间，因为 $0\preceq C\preceq I$，并已数清全部端点重数。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

$M=\left(\begin{smallmatrix}1&1/2\\1/2&1/3\end{smallmatrix}\right)$，$M^{-1}=\left(\begin{smallmatrix}4&-6\\-6&12\end{smallmatrix}\right)$，故 $K(x,y)=4-6(x+y)+12xy$。对 $[0,1/2]$，矩阵为 $\left(\begin{smallmatrix}1/2&1/8\\1/8&1/24\end{smallmatrix}\right)$，行列式 $1/192$，全区间为 $1/12$。比值 $1/16=(1/2)^4$，与缩放式相同。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

$M=\int_0^1 x^2 dx=1/3$，$M_D=\int_0^{1/2}x^2 dx=1/24$，所以母函数为 $1+(z-1)/8$。只有一根，计数只看它是否落在 $[0,1/2]$，成功概率 $1/8$ 就是该根的分布函数在 $1/2$ 的值。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

最大根的分布函数为 $v^{3(3+1)}=v^{12}$，故期望 $\int_0^1(1-v^{12})\,dv=12/13$。均匀端权时用 $v^9$，均值 $9/10$；加入对靠近零的谱点不利的 $x$ 权后，最大根确更靠近一。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

联合事件的概率为 $(3/4-1/4)^4=1/16$。两事件各有概率 $(3/4)^4$，积是 $(3/4)^8$，与 $1/16$ 不同。双端点在某种放大后有独立极限，并不要求在每个有限 $p$ 下已独立。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

记 $q=p^2$。边距各自期望 $1/(q+1)$。联合尾为 $(1-u-v)^q$ 当 $u,v\ge0,u+v\le1$，否则为零，故
$$
\mathbb E[UV]=\int_0^1\int_0^{1-u}(1-u-v)^q\,dv\,du
             =\frac1{(q+1)(q+2)} .
$$
减去两边际均值乘积，得协方差 $-1/[(q+1)^2(q+2)]$。乘 $q^2$ 后趋零，符号在所有有限 $p$ 下仍为负。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

$c_3=\Gamma(3/2)/[\sqrt\pi\Gamma(1)]=1/2$，幂指数为零，所以 $R_{ij}$ 在 $[-1,1]$ 上均匀，$q_3(u)=1-u$。$N_p=210$，有 $210(1-u)=1$ 当且仅当 $u=209/210$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

$N_p q=1/2$，定理38.2给 $\mathbb P(W_p=0)\to e^{-1/2}$。该极限并不是对每个 $p$ 的精确概率估计；任意有限 $p$ 可直接用 $\mathbb P(W_p>0)\le N_pq=1/2$，不需要用渐近分布代替严格上界。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

图有五个使用顶点、两个分量。取三角形中的两条边及另一分量的一条边，生成森林有三条边，成功概率 $q^3$。指定该类四条边的标号与顺序总数为 $O(p^5)$（顺序只有常数种），所以所有这类图的贡献不超过 $O(p^5 q^3)=O(p^{-1})$，趋于零。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

不相交的两条边分别由独立向量决定；相交的两条边形成有叶顶点的森林，也具有独立指标。于是所有两项协方差都为零，$\operatorname{Var}(W_p)=N_pq(1-q)$；对有序不同边求和给 $\mathbb E[(W_p)_2]=N_p(N_p-1)q^2$。这些只是前两阶的信息。比如取 $m=2,p=3,u>1/2$ 充分接近一，给定第一方向，在模 $\pi$ 的方向圆上第二、第三方向须同时落在第一方向附近半宽 $\delta=\arccos u$ 的弧内，概率 $q^2$；条件下两方向之差绝对值小于 $\delta$ 的概率为 $3/4$（在边长 $2\delta$ 的方形中去掉两个三角）。当 $\delta<\pi/3$ 且足够小不发生另一端的周期重叠时，三条边共同成功概率为 $3q^2/4$，不是 $q^3$。所以连 $\mathbb P(W_p=3)$ 都可能不同于二项律。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

固定维数的公式取 $(m-1)/2=1$ 和 $c_3/(m-1)=1/4$，所得生存函数是 $\exp(-t/4)$，即速率 $1/4$ 的指数分布。该极限分布的均值为 $\int_0^\infty e^{-t/4}dt=4$，并未声称原序列的均值也趋于此值。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

引理给 $1\le A_m/I_m\le1+(1-u^2)/[(m-1)u^2]$，代入得到上界增量 $(24/25)/(400/25)=24/400=0.06$。精确 $q_m=2c_m I_m$，用 $2c_m A_m$ 近似的相对误差恰为 $A_m/I_m-1$，故至多百分之六。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

$\log p=m^{1/3}+o(1)$，同时是 $o(m)$ 和 $o(\sqrt m)$，所以直接由定理39.2的加强情形得到指定的分布收敛。它还给 $mM_p^2/(4\log p)\to1$（依概率），故 $m^{2/3}M_p^2\to4$，取非负平方根得 $m^{1/3}M_p\to2$（依概率）。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

代入 $a=1/4$ 有 $u_a=\sqrt{1-e^{-1}}$。最大相关依概率趋于该常数，而 $Y_p-4\log p+\log m$ 的极限分布函数为
$$
x\longmapsto \exp\left[-\frac{e^{-x/2}}{\sqrt{2\pi(1-e^{-1})}}\right].
$$

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

$y/(m-1)\to\infty$，所以 $u(y)\to1$，$\sqrt m\,u(y)\to\infty$。又 $p^2 e^{-y/2}=\sqrt m\, e^{-x/2}$，尾估计给 $N_p q_m(u(y))\to e^{-x/2}/\sqrt{2\pi}$。因此利用最大值与零计数的关系和第38章定理，所求概率趋于 $\exp[-e^{-x/2}/\sqrt{2\pi}]$。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

令极限分布函数在 $x_\alpha$ 处为 $1-\alpha$ 并取对数，得
$$
x_\alpha=-2\log[\sqrt{8\pi}(-\log(1-\alpha))].
$$
取 $y=4\log p-\log\log p+x_\alpha$（最终为正），候选阈值为 $\sqrt{1-e^{-y/(m-1)}}$。由分布连续性越阈概率趋于 $\alpha$。若要在相同涨落尺度改用 $mM_p^2$，需额外控制对数展开余项；例如 $\log p=o(\sqrt m)$ 才由本章给出的估计保证余项趋零。仅一阶等价不能确保固定概率分位点的误差可忽略。

</div>
