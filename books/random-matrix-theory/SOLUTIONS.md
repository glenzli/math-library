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
