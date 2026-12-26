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

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

由 (40.6)，对每个 $x,y\in(-1,1)$，$z$ 的取值区间以 $xy$ 为中心，长度为 $2\sqrt{1-x^2}\sqrt{1-y^2}$。固定 $x,y$ 的边界对体积无贡献。用 Fubini 和单位半圆面积，
$$
\operatorname{Vol}(\mathcal E_3)=2\left(\int_{-1}^1\sqrt{1-x^2}\,dx\right)^2=\frac{\pi^2}{2}.
$$
在 $m=4,p=3$ 时，(40.3) 中行列式指数为零，两个因子为 $\Gamma(2)/(\sqrt\pi\,\Gamma(3/2))=2/\pi$ 和 $\Gamma(2)/(\pi\Gamma(1))=1/\pi$，其乘积为 $2/\pi^2$，恰为体积的倒数。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

命题 40.1 的两个因子具有 Beta 参数 $(2,1/2)$、$(3/2,1)$，参数和都是 $5/2$。由独立性，行列式的均值为 $(4/5)(3/5)=12/25$。Beta$(a,b)$ 的二阶矩为 $a(a+1)/[(a+b)(a+b+1)]$，故行列式的二阶矩为 $(24/35)(3/7)=72/245$，于是
$$
\operatorname{Var}(\det R)=\frac{72}{245}-\left(\frac{12}{25}\right)^2=\frac{1944}{30625}.
$$
$\det R$ 是平方体积；若问题问体积的方差，需要用 (40.2) 的 $s=1/2$ 和 $s=1$，不能把这里的方差再开平方。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

以 $x,y$ 为例，给定 $U_1$，它们来自独立方向 $U_2,U_3$，因此条件独立。旋转不变性使两个条件分布都不依赖于 $U_1$，积分后即为无条件独立。其余两对分别给定它们共享的方向，论证相同。每个内积的均值为零，来自一根方向的符号对称。旋转不变性给 $\mathbb E[U_3U_3^\mathsf T]=I_m/m$（迹为一），故
$$
\mathbb E[yz\mid U_1,U_2]=\langle U_1,U_2\rangle/m=x/m.
$$
同样 $\mathbb E x^2=1/m$，于是 $\mathbb E xyz=1/m^2>0$。若三者相互独立，该期望等于三个均值之积即零，矛盾。这个计算也适用于 $m=1$ 的双点球面。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

给定 $U_1,U_2$，令 $e=(U_2-xU_1)/\sqrt{1-x^2}$。由于 $m\ge3$，几乎必然 $|x|,|y|<1$，$e$ 是 $U_1^\perp$ 中的单位向量。令 $G$ 为产生 $U_3$ 的高斯向量，分作 $G=aU_1+H$；条件于上述两方向，$a$ 为标准正态，$H$ 为 $U_1^\perp$ 的标准高斯，且二者独立。于是 $y=a/\sqrt{a^2+\|H\|^2}$，而
$$
W=\left\langle e,\frac{U_3-yU_1}{\sqrt{1-y^2}}\right\rangle
=\left\langle e,\frac{H}{\|H\|}\right\rangle.
$$
条件于 $U_1,U_2$，$H/\|H\|$ 与 $(a,\|H\|)$ 独立，故 $W$ 和 $y$ 条件独立；$W$ 的条件分布又与这两根给定方向无关，从而 $W$ 与 $(x,y)$ 独立。在 $m-1$ 维空间中取一个坐标时，其方向坐标的平方是一个自由度一的卡方变量除以独立的这个变量与自由度 $m-2$ 卡方量的和，得到所给 Beta 律。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

令 $s=-1$，推论 40.2 的条件变为 $1<(m-p+1)/2$，等价于 $m>p+1$；取等时最后一个因子在零点给出对数发散。满足条件时，对每个 $j\ge2$ 用两次 $\Gamma(v)=(v-1)\Gamma(v-1)$，得到
$$
\mathbb E[(\det R)^{-1}]=\prod_{j=2}^p\frac{m-2}{m-j-1}.
$$
$p=1$ 时没有这类随机高度因子，$R=(1)$，逆行列式始终等于一，即使 $m=1$ 或 $m=2$。而 $p>m$ 时矩阵奇异，不存在有限的逆行列式。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

设 $k=\operatorname{rank}(S)=\operatorname{rank}(R)$。题设给 $\lambda_k(S)=9/10$，在 (41.1) 中用 $\delta\le1/10$，得 $\lambda_k(R)\in[9/11,1]$。若 $p>m$，则 $k\le m<p$，最末的 $\lambda_p(R)$ 等于零，不受该正区间的下界约束。正确对应的是第 $k$ 个特征值，不是固定下标 $p$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

令 $u=\sqrt{8\log(2p/\alpha)/m}$，题设保证 $u<1$，代入 (41.3) 得 $\mathbb P(\delta>u)\le\alpha$。对任意 $i$ 且 $\lambda_i(S)>0$，在同一事件上同时有
$$
\frac{|\lambda_i(R)-\lambda_i(S)|}{\lambda_i(S)}\le \frac{u}{1-u}
$$
（函数 $u/(1-u)$ 在 $(0,1)$ 单调递增）。其余 $i$ 给出两个完全相同的零特征值，只应陈述绝对误差为零，不能除以零谈相对误差。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

令 $u=r/(4+2r)$。当 $0<r\le1$ 时有 $0<u\le1/6$，且 $4u/(1-2u)=r$。因此只要
$$
m\ge \frac{8(4+2r)^2}{r^2}\left(p\log9+\log(2/\alpha)\right),
$$
定理 41.4 的概率上界就不超过 $\alpha$。这是保证全部谱接近一的充分条件，不是必要条件或最佳常数。固定误差与置信水平时，这里样本数的充分条件随 $p$ 线性增长，而只控制各列长度只需克服 $\log p$，因为长度只涉及坐标方向。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

各非对角元等于 $a_p$。在 $\mathbf1$ 方向的特征值是 $1+(p-1)a_p$，在其正交补上是 $1-a_p>0$，故确为相关矩阵。对任意有界连续函数 $f$，第一方向在经验测度中的贡献最多为 $\|f\|_\infty/p$，其余贡献为 $(1-1/p)f(1-a_p)\to f(1)$，这给出弱收敛到 $\delta_1$。但最大值 $1+(p-1)/\sqrt p$ 趋于无穷。定理 41.5 假定各方向相互独立且球面均匀；这里是确定的等相关矩阵，不满足该抽样条件。即使一个矩阵序列在其他场景中具有某个经验谱弱极限，弱极限也不能单独控制最大特征值。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

取正文所述的 $V$。由于 $V^\mathsf T\mathbf 1_n=0$，第 $j$ 列的投影等于 $\sigma_j V^\mathsf TG_j$；它归一化时，正因子 $\sigma_j$ 约掉。每个 $V^\mathsf TG_j$ 是协方差 $I_{n-1}$ 的中心高斯，按列独立，因此方向分布正是前章的实球面模型。命题 40.1 给出秩为 $\min(p_n,n-1)$，所以零特征值的比例恰为 $(p_n-(n-1))_+/p_n$，趋于 $1-1/\gamma$。该比例由秩给出，不应仅从弱收敛读取。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

协方差差为 $(1-a)(1-b)$。若 $x'=x$，则 $a=1$，差为零，是同一行所需的全组相等；若 $y'=y$，则 $b=1$，差也为零。若 $x'=-x,y'=-y$，则 $a=b=-1$，差为四：双线性坐标在双反号时不变，$X$ 的协方差为二；相加的线性场完全反号，$W$ 的协方差为负二。坐标方差相同只验证了同一行、同一列的对角项，不控制跨行 Hessian 乘上的协方差差，不能单独推出比较。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

两个数组中每一行的方差都是一，而跨行协方差分别为一和零，满足引理条件。$\min(X_{11},X_{21})=X_{11}$，期望为零。对独立高斯，有
$$
\min(Y_{11},Y_{21})=\frac{Y_{11}+Y_{21}}2-\frac{|Y_{11}-Y_{21}|}2.
$$
差服从 $\mathcal N(0,2)$，绝对值均值为 $2/\sqrt\pi$，故最小值期望为 $-1/\sqrt\pi$。这例子也说明相关性增强可以减少向下的极端偏离。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

唯一的正奇异值是二维标准高斯半径 $r$，密度 $r e^{-r^2/2}$（$r>0$），故分布函数在 $t\ge0$ 为 $1-e^{-t^2/2}$，在负半轴为零。用非负变量的尾积分，期望为 $\int_0^\infty e^{-t^2/2}\,dt=\sqrt{\pi/2}=a_2$。由 (42.2)，它位于 $[a_2-a_1,a_2+a_1]$，其中 $a_1=\sqrt{2/\pi}$，但实际值正是中点，并非两个边界。若 (42.4) 中 $t\ge a_2-a_1$，则下尾阈值 $a_2-a_1-t\le0$，此时没有正长度落在阈值以下。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

以 $v=r^2/2$ 换元，径向密度给
$$
a_d=\frac{\int_0^\infty r^d e^{-r^2/2}\,dr}{\int_0^\infty r^{d-1}e^{-r^2/2}\,dr}
=\sqrt2\,\frac{\Gamma((d+1)/2)}{\Gamma(d/2)}.
$$
乘 $a_{d-1}$ 消掉中间 Gamma 函数，再用递推即得 $2\Gamma((d+1)/2)/\Gamma((d-1)/2)=d-1$。由 Jensen，$a_{d-1}\le\sqrt{d-1}$，所以 $a_d\ge\sqrt{d-1}$。结合 $a_d\le\sqrt d$，
$$
0\le \sqrt d-a_d\le \sqrt d-\sqrt{d-1}=\frac1{\sqrt d+\sqrt{d-1}}.
$$
特别地，这个有符号误差是 $O(d^{-1/2})$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

例 42.4 给出一个共同事件，其失败概率至多 $2e^{-t^2/2}=\alpha$。按奇异值平方除以 $m$，所求区间为
$$
\left[\frac{(\sqrt{m-1}-\sqrt p-t)_+^2}{m},
\ \frac{(\sqrt m+\sqrt p+t)^2}{m}\right].
$$
因为平方前下界已取非负部分，求平方的次序是安全的。若 $m>1+(\sqrt p+t)^2$，括号内原量为正，故区间严格离开零。即使不满足这个充分条件，仍可能满秩，但此界不足以量化最小特征值远离零。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

代入 $\sqrt\gamma=2$，由定理 43.3 得 $\lambda_{\max}(R)\to9$、$\lambda_{\min}^+(R)\to1$。零特征值比例是 $(p_m-m)_+/p_m$，趋于 $3/4$。两端的比值给 $\kappa_+(R)\to9$。通常条件数要求在整空间上可逆，而最终 $p_m>m$，故通常条件数为无穷（或不定义）；不能用九替代。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

取 $n\ge2$。中心化后用到的实球面维数为 $m=n-1$，每维中 $p_n=2n-1>m$，故秩几乎必然为 $n-1$，零数为 $n$。不减均值时有效维数为 $m=n$，秩为 $n$，零数为 $n-1$。但 $p_n/(n-1)$ 与 $p_n/n$ 都趋于二；定理 43.3 给两种情形同一个正边缘 $(\sqrt2-1)^2$。有限维零数的区别与极限正边缘相同并不冲突。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

这里 $t=\sqrt{2\log80}$、$u=\sqrt{8\log8000/10000}<1$，$d=m,q=p$。因为 $p\le m$，矩阵几乎必然满秩。所有特征值以至少 $19/20$ 的概率同时落入
$$
\left[\frac{(\sqrt{9999}-10-\sqrt{2\log80})^2}{10000(1+u)},
\ \frac{(110+\sqrt{2\log80})^2}{10000(1-u)}\right].
$$
左端括号严格为正，例如 $\sqrt{9999}>99$ 且 $\sqrt{2\log80}<3$；这个置信区间约为 $[0.698,1.395]$（此处将两端向外取整）。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

由一阶矩收敛，原本每张阵的特征值平均数最终不超过某个固定常数 $C$，故至少有一个特征值 $\lambda_p$ 不超过 $C$。把这个条目改为 $1/p$。对有界连续 $f$，经验谱积分的改变量绝对值至多 $2\|f\|_\infty/p\to0$。任意固定 $k\ge1$ 的矩改变量绝对值也至多 $(p^{-k}+C^k)/p\to0$，所以两种收敛都保留，而新阵的最小值至多 $1/p$ 并仍为正。如果改掉一个大小随 $p$ 无界的条目，单个条目对高阶矩也可能留下非零贡献；因此保留全部固定阶矩不能只诉诸特征值比例为 $1/p$。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

由 $|1-\sqrt\gamma|=|1-\gamma|/(1+\sqrt\gamma)$，
$$
(\gamma-1)^2K(\gamma)=(1+\sqrt\gamma)^4\longrightarrow 16.
$$
这是固定长宽比参数所对应的极限函数在 $\gamma=1$ 邻域的性质，并不提供当 $p_m/m\to1$ 时、关于 $\gamma$ 一致的谱误差界。定理 43.3 对这组矩阵只给最小正特征值趋零；若 $p_m=m$，$K(p_m/m)$ 甚至未定义，但每一维的 $\kappa_+(R)$ 都几乎必然有限。要得到随维数差变化的渐近式，需在比 (43.2) 更细的谱尺度上重新分析。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

总体逆矩阵的前两个对角元为 $1/4,1$，故 $q_a=2^2/4+1^2=2$。此处 $\nu=m-p+1=8$，由推论 44.3，
$$
\mathbb E T_a=\frac{12\cdot2}{8-2}=4,
\qquad
\operatorname{Var}(T_a)=\frac{2(12\cdot2)^2}{(8-2)^2(8-4)}=8.
$$
不能用 $\|a\|^2=5$ 代替 $q_a$；总体协方差改变了方向尺度。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

把样本均值去掉等于把样本行方向投影到 $\mathbf1_n^\perp$，留下 $m=n-1$ 个标准高斯行坐标。为抽出一个自变量方向，还要将对应列投影到剩下 $p-1$ 列的正交补，故剩余自由度为 $(n-1)-(p-1)=n-p\ge1$。记中心化样本阵为 $S$，$T_a=a^\mathsf T S^{-1}a$，则由 (44.6) 所求区间为
$$
\left[\frac{c_{n-p,0.025}}{n-1}T_a,\ \frac{c_{n-p,0.975}}{n-1}T_a\right].
$$
这套分母对应的是 $S$ 以 $n-1$ 归一；若更换 $S$ 的归一，必须同步调整区间中的换算因子。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

由 $P_h g=h\langle h,g\rangle/\|h\|^2$ 可得 $\|(I-P_h)g\|^2=\|g\|^2-\langle g,h\rangle^2/\|h\|^2=\|g\|^2(1-r^2)$。由 (44.1) 再乘分母归一因子三，得到指定式。条件于 $h$，该平方长度为 $\chi^2_2$，它几乎必然为正，然而其密度在零附近趋于 $1/2$，故倒数的一次矩含有发散积分 $\int_0^\epsilon z^{-1}e^{-z/2}\,dz/2$。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

逐个条目用 $(m-p-1)[S^{-1}]_{ij}/m$ 即可，推论 44.4 的矩阵等式给出其无偏性。对 $\Sigma=I_p$ 且 $i\ne j$，把第 $i$ 列变号并保持别列不动。记对应的正交对角符号矩阵为 $J$，则 $S\mapsto JSJ$、$S^{-1}\mapsto JS^{-1}J$，让 $(i,j)$ 元恰好变号，而高斯矩阵的分布不变。该元可积（由推论 44.3 的对角一次矩及半正定界），因此它的期望与自身的负数相等，只能为零。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

由 (44.2)，$1/T_a$ 与 $Z/(m q_a)$ 同分布，故均值为 $\nu/(m q_a)$，方差为 $2\nu/(m^2 q_a^2)$。若 $m\to\infty$、$p/m\to\gamma\in[0,1)$、$q_a\to c>0$（方向和总体矩阵可随维数确定地变化），则这些均值趋于 $(1-\gamma)/c$，方差趋于零，给出 $L^2$ 收敛。$1/T_a$ 的前两阶矩在任意正自由度下都存在；即使 $p=m$ 时 $\nu=1$ 且 $\mathbb E T_a=\infty$，$1/T_a$ 的期望依然是有限的 $1/(m q_a)$。两者的矩分别涉及卡方分布的正次幂和负次幂。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

$q=6$。定理 45.2 给均值 $8/5$，推论 44.3 给单项逆对角元的方差为 $2\cdot8^2/(5^2\cdot3)=128/75$。由 (45.3) 协方差是方差的 $1/6$，即 $64/225$。因此
$$
\operatorname{Var}(L)=\tfrac12(128/75+64/225)=224/225.
$$
若误判独立，就删去了协方差项，得到 $64/75$，比真实值少 $32/225$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

用均值平方 $m^2/(q-1)^2$ 除式 (45.2)，得到相对方差 $2(m-1)/[p q(q-3)]$。由 Chebyshev，
$$
\mathbb P\left(\left|\frac{L}{\mathbb E L}-1\right|>\epsilon\right)
\le \min\left(1,\frac{2(m-1)}{\epsilon^2 p q(q-3)}\right).
$$
对于很小的 $\epsilon$，截为一比未截的上界更紧；这条式子没有假设逆对角元之间独立。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

$q/\sqrt m\to1$，并满足定理 45.3 第二种情形。因为 $L/\sqrt m=(\sqrt m/q)(q/m)L$，乘上趋一且最终有界的确定系数，保持在 $L^2$ 中趋于一。式 (45.4) 给 $(q/m)L$ 的方差为 $O(1/m)$，而对每个固定正阈值，Chebyshev 所给的 $O(1/m)$ 上界不能求和。因此用这条上界和第一 Borel–Cantelli 不能直接得到该结论，但也不能据此否定几乎必然收敛。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

定理 45.3 给 $L\to2$ 几乎必然。$q/m\to1/2$，故 $\widetilde L=(q-1)L/m\to1$，且有限样本中 $q>1$ 时 $\mathbb E\widetilde L=1$。方差公式给
$$
\lim_m m^2\operatorname{Var}(L)=\frac{2}{(1/2)(1/2)^4}=64.
$$
对 $\widetilde L$ 的方差再乘确定因子 $((q-1)/m)^2\to1/4$，得到极限十六。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

在所有这五种情形中均有 $m\ge p$，标准高斯矩阵都几乎必然满列秩，故 $S$ 可逆。$q=0,1$ 时 $L$ 的一次、二次矩都发散；$q=2,3$ 时一次矩有限但二次矩发散；$q=4$ 时二者都有限。这由单个对角元的卡方负矩门槛以及对角元非负、有限和的二次矩界得到。令 $q=4$，由 (45.4) 的极限为 $8/9$。坐标的有限二阶矩不表示这些坐标相互独立，而且归一化后的各对角元由 (45.3) 保持正的成对协方差，故平均的方差仍可能趋于正值。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

各基坐标的方差是 $1/n$。一个对角元只包含相应 $E_{jj}$ 的坐标，所以方差为 $1/n$。非对角元实部、虚部各来自对应基坐标除以 $\sqrt2$，方差都是 $1/(2n)$，且两者独立。对不带共轭的乘积，有
$$
\mathbb E H_{ij}H_{kl}=\frac1n\sum_a (Q_a)_{ij}(Q_a)_{kl}=\frac1n\delta_{il}\delta_{jk}.
$$
特别地，当 $i\ne j$，$\mathbb EH_{ij}^2=0$，而 $\mathbb EH_{ij}H_{ji}=1/n$，恰好反映共轭成对的关系。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

记 $R=(z-g)^{-1}$，则 $zR=1+gR$ 且 $\partial_g R=R^2$。由一维正态密度分部积分得 $z\mathbb ER=1+\mathbb ER^2$。若误换成 $(\mathbb ER)^2$ 就漏掉了中心化的复平方。它确实可以非零：取 $z=i\eta$，$\operatorname{Re}R=-g/(g^2+\eta^2)$、$\operatorname{Im}R=-\eta/(g^2+\eta^2)$。实、虚部的交叉中心矩为零（奇偶性）；实部方差乘以 $\eta^4$ 由支配收敛趋于 $\mathbb E g^2=1$。虚部方差至多是 $\mathbb E(\operatorname{Im}R+1/\eta)^2\le \mathbb E g^4/\eta^6$。所以 $\eta^4[\mathbb ER^2-(\mathbb ER)^2]\to1$，两种平方不能互换。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

谱展开给
$$
-2\eta\operatorname{Im}G_n(E+i\eta)
=\frac1n\sum_{i=1}^n\frac{2\eta^2}{(E-\lambda_i)^2+\eta^2}.
$$
当 $|E-\lambda_i|\le\eta$ 时，分母至多 $2\eta^2$，所以这项至少贡献 $1/n$，在边界取 $1/n$、在中心取 $2/n$。剩下各项非负，故和式控制区间经验质量。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

四个值的平方为 $1,1,-1,-1$，所以 $\mathbb EX^2=0$，而四个值的模长都是一，故 $\mathbb E|X|^2=1$。若改用 $Y=i\xi$，其中 $\xi$ 以概率各一半取 $\pm1$，则 $Y$ 仍中心化，$\mathbb E Y^2=-1$ 且 $\mathbb E|Y|^2=1$，取模后恰好相等。这表明 (46.4) 的不等式可以取等，但平方的相位信息仍与方差不同。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

用带虚部的界，$\mathbb E|G_n-M_n|^2\le C/(n^2\eta_n^3)=C n^{-1/2}$，趋于零。只用 $\|R\|\le1/\eta_n$ 则给 $1/(n^2\eta_n^4)=1$，没有趋零。第一个界利用的是半径 $\eta_n$ 附近真正聚集了多少谱质量；条件 $-\operatorname{Im}M_n\le C$ 若未另行证明，不能把它当成由范数界自动给出的性质。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

两个根为 $i(\eta\pm\sqrt{\eta^2+4})/2$。其中只有取负号时虚部为负，所以这是 $G_{\mathrm{sc}}(i\eta)$。另一根为 $z-G_{\mathrm{sc}}$，其虚部等于 $\eta-\operatorname{Im}G_{\mathrm{sc}}\ge\eta$。复数间距离不小于其虚部之差，故下界为 $\eta-\operatorname{Im}w$，如题所示。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

$\eta_n=n^{-1/2}$ 时 $A_n=n^{-1/2}$，$A_n+2A_n^2\to0$，因此可推出均方收敛。$\eta_n=n^{-3/4}$ 时 $A_n=n^{1/4}$，上界不仅不趋零，反而发散。上界变差不表示所控的误差必然变大；想判定后一尺度，须换用更精细的预解式控制。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

这里 $\ell_n=n^{-3/5}$、$E_n=0$。定理使用 $\eta_n=(n^{-2/3}n^{-3/5})^{1/2}=n^{-19/30}$，因此 $\eta_n/\ell_n=n^{-1/30}\to0$ 且 $n^2\eta_n^3=n^{1/10}\to\infty$。$n\ell_n=n^{2/5}$，由 (47.3) 得所求极限 $\rho_{\mathrm{sc}}(0)=1/\pi$，收敛在 $L^1$ 中成立，故也依概率成立。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

若 $r(x)>D\ge\ell$，则 $x\notin I$，并且 $\phi(x)\le\eta\ell/(\pi r(x)^2)$。在每一层 $2^jD<r\le2^{j+1}D$，两个端点附近的覆盖区间总长度为 $O(2^jD)$，且 $2^jD\ge\eta$，故期望谱质量为 $O(2^jD)$。乘以该层的 $\phi$ 上界 $O(\eta\ell/(2^{2j}D^2))$，得到 $O(2^{-j}\eta\ell/D)$，对 $j\ge0$ 求和即可。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

得到 $\eta_n=n^{-2/3}(\log n)^{1/2}$，故 $A_n=(\log n)^{-3/2}$。以 $\ell_n$ 归一的随机平滑谱与半圆平滑谱之间的期望误差是 $O(\sqrt{A_n+2A_n^2})=O((\log n)^{-3/4})$。去平滑的期望误差经同样归一是
$$
O\left(\frac{\eta_n}{\ell_n}\bigl(1+\log(\ell_n/\eta_n)\bigr)\right)
=O\left(\frac{1+\log\log n}{\sqrt{\log n}}\right).
$$
两项都趋零。若不归一，应将这两个上界各乘 $\ell_n$。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

$X_f=iN_A$，而中心化绝对平方不受乘 $i$ 影响。由 (48.1)，
$$
\operatorname{Var}_{\mathbb C}(X_f)=\int_A K_n(x,x)\,dx-\iint_{A\times A}|K_n(x,y)|^2\,dx\,dy
=\iint_{A\times A^c}|K_n(x,y)|^2\,dx\,dy,
$$
最后一步用投影性质 $\int|K_n(x,y)|^2\,dy=K_n(x,x)$，与命题 11.2 一致。而不取共轭时 $(X_f-\mathbb E X_f)^2=-(N_A-\mathbb E N_A)^2$，期望是方差的负数，不能作为复方差使用。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

$n=1$ 时，$K_1(x,x)=\phi_0(x)^2$ 是唯一谱点的密度。(48.1) 中双重下标只有 $a=b=0$，被减项为 $|\int f\phi_0^2|^2=|\mathbb EX_f|^2$，因此所得就是单点观察的普通复方差。若 $f=c$，由 $\int\phi_0^2=1$，第一项和被减项都是 $|c|^2$，完全抵消。对一般 $n$，常数检验函数同样方差为零，因为核秩固定而总粒子数就是 $n$。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

旧因子为 $n^{3s-2}$，新因子为 $n^{s-1}$，后者与前者之比是 $n^{1-2s}$。所以 $s<1/2$ 时旧界更小，$s=1/2$ 时相同，$s>1/2$ 时新界更小（均指 $n>1$）。当 $s=1$，新因子 $B=1$，(48.2) 的均方上界等于三，不趋于零。该估计不能保证这一宽度的均方收敛；它也不提供反方向的非收敛结论。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

取 $\ell_n=(\log n)^c/n$，则 $n\ell_n=(\log n)^c\to\infty$ 且 $\ell_n\to0$。证明选用 $\eta_n=\sqrt{\ell_n/n}=(\log n)^{c/2}/n$，它小于区间长度但仍包含发散数量的平均间距。由 (48.3)，$N_{I_n}/(\log n)^c\to\rho_{\mathrm{sc}}(E_0)$，收敛在 $L^2$ 中成立。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

因为 $\rho_{\mathrm{sc}}(E_0)>0$，定理 48.3 蕴含 $\mathbb E N_{I_n}\sim n\ell_n\rho_{\mathrm{sc}}(E_0)$，故最终期望严格为正。对计数取 $f=\mathbf1_{I_n}$，(48.1) 给 $\operatorname{Var}(N_{I_n})\le\mathbb E N_{I_n}$。除以期望的平方得相对方差上界 $1/\mathbb E N_{I_n}=O((n\ell_n)^{-1})$。对任意 $\epsilon>0$，Chebyshev 给
$$
\mathbb P\bigl(|N_{I_n}/\mathbb E N_{I_n}-1|>\epsilon\bigr)
\le\frac{1}{\epsilon^2\mathbb E N_{I_n}}.
$$
它只关乎相对精确期望的随机偏差，不包含用极限密度替代精确期望造成的偏差。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

取 $a=1,b=2$。由定理 49.3，$N_{I_n}/(n\ell_n^{3/2})\to 2(2^{3/2}-1)/(3\pi)$，在 $L^2$ 中成立。对确定性半圆质量，
$$
\frac1{\ell_n^{3/2}}\int_{2-2\ell_n}^{2-\ell_n}\rho_{\mathrm{sc}}(x)\,dx
=\frac1\pi\int_1^2\sqrt u\sqrt{1-u\ell_n/4}\,du
\longrightarrow\frac2{3\pi}(2^{3/2}-1).
$$
换元后的被积函数在固定区间上一致趋于 $\sqrt u/\pi$，所以积分取极限成立。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

$\ell=n^{-3/5}$ 给 $Q=n\ell^{3/2}=n^{1/10}$，而 $\eta=\ell/\sqrt Q=n^{-13/20}$。去平滑的误差除以 $\ell^{3/2}$ 至多 $O(Q^{-1/2}(1+\log Q))=O(n^{-1/20}\log n)$。平滑预解式造成的归一化误差至多 $O(Q^{-1/4})=O(n^{-1/40})$。本例 $a=0,b=1$，因此 $N_{I_n}/n^{1/10}\to2/(3\pi)$ 在 $L^2$ 中成立。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

$J_n$ 的长度为 $2\eta$，其点离 $2$ 的距离都不超过 $\eta$。代入 (49.1) 并乘 $n$，得
$$
\mathbb E N_{J_n}\le C n\eta\bigl(\sqrt\eta+(n\eta)^{-1}\bigr)
=C(n\eta^{3/2}+1)=O(1).
$$
对任意 $R>0$，Markov 给 $\mathbb P(N_{J_n}>R)\le C'/R$，于是整个随机变量族紧。紧性不指定极限值或分布，甚至未证明所有子序列有同一个分布极限。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

$r>D\ge K\ell$ 全在区间外，故每个这样的谱点贡献的积分至多 $C\eta\ell/r^2$。在 $2^jD<r\le2^{j+1}D$ 上，端点距 $2$ 只有 $O(\ell)$，由 (49.1) 得期望质量为 $O((2^jD)^{3/2})$：覆盖长度为 $O(2^jD)$，平方根因子为 $O(\sqrt{2^jD})$，且 $B\le\sqrt\ell$。乘两界后该层仅贡献 $O(\eta\ell\,(2^jD)^{-1/2})$，层和为 $O(\eta\ell/\sqrt D)$。第四十七章的层质量只采用常数密度包络 $O(2^jD)$，产生 $O(\eta\ell/D)$；这里利用近边缘的密度消失，当 $D$ 小时得到更紧的界。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

两个窗口分别对应 $(a,b)=(-1,1)$、$(0,1)$，都得到常数 $2/(3\pi)$。因为第一个窗口包含第二个，两计数之差是落在 $(2,2+\ell_n]$ 中的特征值数，除以 $n\ell_n^{3/2}$ 后趋零（例如由两项的 $L^2$ 收敛和三角不等式）。归一化分母趋于无穷，因而这只说明额外计数低于主项数量级，不推出额外计数在每个 $n$ 都是零。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

对 $\beta=1$，三个连接元的分布依次是 $\chi_3/2,\chi_2/2,\chi_1/2$。对 $\beta=2$，依次是 $\chi_6/\sqrt8,\chi_4/\sqrt8,\chi_2/\sqrt8$。由于 $\mathbb E\chi_d^2=d$，两种模型平方期望都是 $3/4,1/2,1/4$。但相同的二阶期望不等于相同的长度分布：例如两种平方变量的方差分别为 $2(4-j)/4^2$ 与 $2(4-j)/(2\cdot4^2)$，后者小一半。分母中的原阶数始终为四。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

由 $B$ 与 $(a,v)$ 独立，给定 $(a,v)$ 时可把 $U(v)$ 当作确定矩阵。共轭不变性给
$$
\mathbb E[f(U(v)^*BU(v))\mid a,v]=\mathbb E[f(B)].
$$
于是 $\mathbb E[f(B')g(a,v)]=\mathbb E[f(B)]\,\mathbb E[g(a,v)]$，且令 $g=1$ 得到 $B'$ 与 $B$ 同分布。若只知道条目独立，不知道共轭不变性，条件期望可能取决于所选定的 $U(v)$，就不能把它从关于 $(a,v)$ 的积分里拿出去。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

递推给
$$
P_1(z)=z,\qquad P_2(z)=z^2-1,\qquad
P_3(z)=z(z^2-1)-4z=z(z^2-5).
$$
三阶谱为 $-\sqrt5,0,\sqrt5$，二阶谱为 $-1,1$，所以有 $-\sqrt5<-1<0<1<\sqrt5$。一阶谱是零，也严格夹在二阶的 $-1$ 与 $1$ 之间；一阶和三阶共用零，并不违反相邻两阶严格交错的结论。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

$P_0=1$、$P_1=z$、$P_2=z^2$。行列式递推 (50.3) 对 $b_1=0$ 仍成立，实根和弱交错仍来自实对称性与主子块关系。但零是 $P_2$ 的重根，也是两相邻前缀多项式的公根，严格交错不成立。证明中由公根推出 $b_{k-1}^2P_{k-2}(z)=0$ 时，只有非零连接元才能推出 $P_{k-2}(z)=0$；连接元为零时这一归纳链条会断掉。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

$\operatorname{Tr}(H^2)=\operatorname{Tr}(J^2)=\sum_j a_j^2+2\sum_{j=1}^{n-1}b_j^2$。对角部分的期望为 $n\cdot 2/(\beta n)=2/\beta$；连接部分的期望是 $2\sum_{j=1}^{n-1}(n-j)/n=n-1$。因此总和为 $n-1+2/\beta$，即 GOE 的 $n+1$ 与 GUE 的 $n$。若 $n\ge2$，最大的连接元期望贡献来自第一个连接元 $b_1$，因为其自由度最大；这并不保证每次抽样的 $b_1$ 都最大。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

由 $a_1=m_1$、$a_1+a_2=\lambda_1+\lambda_2$，以及 (51.1)，得
$$
a_1=w\lambda_1+(1-w)\lambda_2,\qquad
a_2=(1-w)\lambda_1+w\lambda_2,\qquad
b_1=(\lambda_2-\lambda_1)\sqrt{w(1-w)}.
$$
令 $s=(\lambda_1+\lambda_2)/2$、$D=\lambda_2-\lambda_1$、$v=a_2-a_1$，前后两个线性坐标变换绝对 Jacobian 都是一。写 $h=\sqrt{w(1-w)}$，则 $v=D(2w-1)$、$b_1=Dh$。其二元 Jacobian 为 $\big|D((2w-1)h'-2h)\big|=D/(2h)$，因为 $h'=-(2w-1)/(2h)$ 且 $(2w-1)^2+4h^2=1$。所以所求绝对 Jacobian 等于 $b_1/[2w(1-w)]$。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

给 $w_1=t$ 时，其余权重总和为 $1-t$，写 $w_j=(1-t)u_j$（$j\ge2$），其中 $\sum_{j\ge2}u_j=1$。其自由坐标的 Jacobian 为 $(1-t)^{n-2}$。其余权重的密度因子贡献 $(1-t)^{(n-1)(\beta/2-1)}$，积分消去 $u$ 后得到
$$
w_1\sim\operatorname{Beta}\left(\frac\beta2,\frac{(n-1)\beta}2\right).
$$
这也适用于 $n=2$ 时无需积分的情形。均值为 $1/n$。当 $\beta=2,n=3$ 时为 Beta$(1,2)$，尾概率是 $\int_{1/2}^1 2(1-t)\,dt=1/4$。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

直接乘矩阵得 $m_1=a_1$、$m_2=a_1^2+b_1^2$、$m_3=a_1^3+2a_1 b_1^2+a_2 b_1^2$。按 $(a_1,b_1,a_2)$ 求导所得矩阵下三角，对角元依次是 $1,2b_1,b_1^2$，绝对行列式是 $2b_1^3$。当 $n=2,j=1$，式 (51.2) 的指数正是 $4(2-1)-1=3$。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

令 $u_i=\lambda_i-s$，则 $\sum_i u_i=0$，$\sum_i\lambda_i^2=ns^2+\sum_i u_i^2$，且 Vandermonde 与排序限制只依赖于 $u$。线性坐标 $(s,u_1,\ldots,u_{n-1})$ 到 $\lambda$ 的 Jacobian 为与位置无关的非零常数，所以 (51.5) 分解出 $s$ 的密度因子 $\exp(-\beta n^2 s^2/4)$。于是 $s\sim\mathcal N(0,2/(\beta n^2))$ 且与 $u$ 独立。三对角模型中同一个量为 $n^{-1}\sum_j a_j$，由独立对角元的方差 $2/(\beta n)$ 也给出 $2/(\beta n^2)$。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

写 $\lambda_1=s-D/2,\lambda_2=s+D/2$，有 $\Delta=D>0$，平方和是 $2s^2+D^2/2$；该线性换元的绝对 Jacobian 为一。积分消去 $s$，得 $D$ 的密度正比于 $D^\beta e^{-\beta n D^2/8}$（$D>0,n=2$）。令 $Y=(\beta n/4)D^2$，换元后的密度正比于 $y^{(\beta+1)/2-1}e^{-y/2}$，即 Gamma$((\beta+1)/2,2)$。所以 $D\sim2\chi_{\beta+1}/\sqrt{\beta n}$，与例 50.4 的整数参数情形一致。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

$\beta=2$，所以三个 $x_j$ 依次是 $\chi_8/\sqrt8$、$\chi_6/\sqrt8$、$\chi_4/\sqrt8$；两个 $y_j$ 依次是 $\chi_4/\sqrt8$、$\chi_2/\sqrt8$。因 $\mathbb E\chi_d^2=d$，$x_j^2$ 的期望依次为 $1,3/4,1/2$；$y_j^2$ 的期望为 $1/2,1/4$。$\operatorname{Tr}(B^\mathsf TB)$ 等于这五个平方之和，故期望为 $3$，与三列标准化后各自平方长度的期望均为一一致。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

条件于首列 $c$，$U(c)$ 是确定的酉或正交矩阵，独立的其余列左乘 $U(c)^*$ 后仍是独立标准高斯列。条件联合分布和 $c$ 无关，各条目仍是标准高斯的独立乘积构造，所以第一行和剩余行独立。如果第二步的右旋转混进已处理的第一列，已经消出的下方零坐标可能又从其他列混回来；就不能在本步只留一个对角连接和一个上连接，也不能把下一步仍待处理的矩阵严格限定为右下角。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

在 $p=2$ 时，
$$
B^\mathsf TB=\begin{pmatrix}x_1^2&x_1y_1\\x_1y_1&x_2^2+y_1^2\end{pmatrix}.
$$
其特征多项式是 $z^2-z(x_1^2+x_2^2+y_1^2)+x_1^2x_2^2$。行列式等于两个对角积减去连接元的平方，$x_1^2 y_1^2$ 因此抵消。由独立性，$\mathbb E\det S=(\mathbb E x_1^2)(\mathbb E x_2^2)=1\cdot(m-1)/m$。若只取对角乘积，会多出一个严格正的随机项。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

$G$ 几乎必然秩为二：对 $G^\mathsf T$ 的两列用高斯密度避免真子空间。$G^\mathsf TG$ 与 $GG^\mathsf T$ 共享两个正特征值 $s_1^2,s_2^2$，其中 $s_i$ 是 $G$ 的正奇异值。故 $G^\mathsf TG/2$ 的两个正特征值分别是 $GG^\mathsf T/5$ 的正特征值的 $5/2$ 倍，前者另有三个零，后者没有零。交换两个平台上的样本与变量角色时，分母改变不能当成等谱操作。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

$a_1=x_1^2$、$b_1^2=x_1^2y_1^2$ 且 $x_1,y_1$ 独立，故协方差为 $\mathbb E y_1^2\cdot\operatorname{Var}(x_1^2)$。由 (52.2)，$\mathbb E y_1^2=(p-1)/m$，而 $x_1^2=\chi^2_{\beta m}/(\beta m)$ 在分布上成立，其方差为 $2/(\beta m)$。因此所求结果为 $2(p-1)/(\beta m^2)>0$。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

$\kappa=1$ 等价于 $m-p+1=2/\beta$。$\beta=1$ 时 $m=p+1$，故指数速率为 $p(p+1)/2$；$\beta=2$ 时 $m=p$，故速率为 $p^2$。$\beta=4$ 时参数为 $m=p-1/2>p-1$，非整数也在一般模型的定义范围内，不需将其解释为实际矩阵整数行数。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

$p=1$ 时 $\kappa=\beta m/2=c$，Vandermonde 为空乘积，密度就是形状 $c$、尺度 $c^{-1}$ 的 Gamma 律。另一方面 $J=(x_1^2)$，$x_1^2\sim\chi^2_{\beta m}/(\beta m)$，根据卡方的 Gamma 形式也得到同一分布。均值为 $c/c=1$，方差为 $c/c^2=2/(\beta m)$。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

推论 53.3 给 $\lambda_1\sim\operatorname{Exp}(2c)$ 且与 $D$ 独立。若只剩一个平移间距，Vandermonde 项为空，$D$ 的密度正比于 $D^\beta e^{-cD}$（$D>0$），于是 $D$ 服从形状 $1+\beta$、尺度 $c^{-1}$ 的 Gamma 律。两者均值依次为 $1/(2c)$ 和 $(1+\beta)/c$；因此即使第一个点服从指数分布，间距也不和它同分布。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

由 $a_1=x_1^2,b_1=x_1y_1,a_2=x_2^2+y_1^2$，导数矩阵为
$$
\begin{pmatrix}
2x_1 & 0 & 0\\
y_1 & x_1 & 0\\
0 & 2y_1 & 2x_2
\end{pmatrix},
$$
其行列式 $4x_1^2x_2$ 为正，并符合 (53.1)。除了两个对角的平方变换，还要把连接变量 $y_1$ 换成 $b_1$，其中固定 $x_1$ 后乘了一个尺度 $x_1$；漏掉此因子便会改变末尾的行列式幂。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

$B$ 的前 $p-1$ 行作用在 $\mathbb R^p$ 上有非零核，取一个核中的单位向量 $v$。由于最后一行只有 $x_p$ 一个非零元素，$\|Bv\|^2=x_p^2|v_p|^2\le x_p^2$，因此 $\lambda_1(J)=\min_{\|u\|=1}\|Bu\|^2\le x_p^2$。由 (52.2)，$\mathbb E x_p^2=(m-p+1)/m\to0$，因为 $p-1>0$。对任意 $\epsilon>0$，Markov 上界给 $\mathbb P(\lambda_1(J)>\epsilon)\le (m-p+1)/(m\epsilon)\to0$，无需将不同 $m$ 的随机阵放到同一个概率空间。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

$J_n^0$ 对角为零且实对称，所以其平方迹是非零连接元平方的两倍之和：
$$
\frac1n\operatorname{Tr}[(J_n^0)^2]
=\frac2n\sum_{j=1}^{n-1}(1-j/n)
=\frac{n-1}{n}\longrightarrow1.
$$
这与 (54.2) 的 $r=1$ 值 $\binom21/2=1$ 一致；有限维中的差 $1/n$ 来自没有边界外连接。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

由 $b_j=\chi_{n-j}/\sqrt n$ 在分布上成立，(54.1) 给 $\mathbb P(|b_j-b_j^0|>t)\le2e^{-nt^2/2}$。对 $n-1$ 个位置用并集界，失败概率至多 $2(n-1)e^{-nt^2/2}$。例如取 $t_n=\sqrt{6\log n/n}$（$n\ge2$），它趋零，且失败概率至多 $2n^{-2}$，可以求和。此处甚至不需要使用各位置的联合独立性。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

$\beta_n n=\sqrt{\log n}\to\infty$，而 $\beta_n n/\log n\to0$。因此适用第一套条件，但不能援引第二套条件得到谱边结论。(54.3) 的上界为 $10/\sqrt{\log n}$。对单位 Lipschitz 常数，单个谱平均与冻结阵谱平均之差的平方期望至多就是这个上界，不必再取一次平方根；若写成均方根误差才是 $O((\log n)^{-1/4})$。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

此时 $\beta_n n=n^{1/2}$，所以定理证明取 $t_n=4n^{-1/4}\sqrt{\log n}$。给出的几乎必然最终上界为 $\|J_n-J_n^0\|\le3t_n$，数量级是 $O(n^{-1/4}\sqrt{\log n})$。由 Rayleigh 极大表示，$|\lambda_{\max}(J_n)-\lambda_{\max}(J_n^0)|\le\|J_n-J_n^0\|$。这控制的是相对于有限维冻结阵的偏移，而不是冻结谱边本身趋到二的误差速率。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

在距端点至少 $2r$ 的任一起点，所有含 $r$ 个 $+1$ 与 $r$ 个 $-1$ 的回路都存在且权重为一，恰好 $\binom{2r}r$ 条；边界起点仅 $O(r)$ 个，归一化后对固定 $r$ 的误差趋零。奇数阶没有闭路。另一方面，$2\cos\Theta=e^{i\Theta}+e^{-i\Theta}$，均匀角积分只留下展开中的常数项，偶数阶常数项正是 $\binom{2r}r$，奇数阶为零。因此常连接元的极限是反正弦型，而上章半圆偶矩的多出来的 $1/(r+1)$ 来自位置曲线的平均。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

给定 $u$ 时，角平均消去 $\cos\theta$，并给 $\cos^2\theta$ 的均值 $1/2$，所以一、二阶局部平均为 $a(u)$ 及 $a(u)^2+2b(u)^2$。对 $U$ 均匀于 $[0,\gamma]$，$a(U)=1+\gamma-2U$ 的均值为一，方差为 $\gamma^2/3$。又
$$
\mathbb E b(U)^2=\gamma-(1+\gamma)\gamma/2+\gamma^2/3=\gamma/2-\gamma^2/6.
$$
于是混合分布二阶矩为 $1+\gamma^2/3+2(\gamma/2-\gamma^2/6)=1+\gamma$，与第四章一致。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

右端等于两个非负根号之和的平方，根号都随 $u$ 不增，故右端不增。左端是它们之差的平方；根号差非负，且等于 $(1-\gamma)/(\sqrt{1-u}+\sqrt{\gamma-u})$，故不减。在 $u=0$，区间端点为 $(1-\sqrt\gamma)^2,(1+\sqrt\gamma)^2$；到 $u=\gamma$ 时 $b(u)=0$，两个端点合于 $1-\gamma$。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

$a_\gamma=1/4,b_\gamma=9/4$，所以 $C=(5-a_\gamma)(5-b_\gamma)=209/16$。混合变换是 $4\int_0^{1/4}(C+20u)^{-1/2}\,du=(2/5)(\sqrt{C+5}-\sqrt C)$。$\sqrt{C+5}=17/4$，于是得到 $(17-\sqrt{209})/10$。用第五章 (5.5) 同样是 $[5+1/4-1-\sqrt{209}/4]/(2\cdot(1/4)\cdot5)=(17-\sqrt{209})/10$。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

$p=m$ 时最后一个对角元仍有自由度 $\beta(m-p+1)=\beta>0$，其他对角元也有正自由度，所以 $B$ 几乎必然可逆，$J=B^\mathsf TB$ 正定。但 $\gamma=1$ 且固定 $\beta$ 满足定理 55.3，因此 $\lambda_{\min}(J)\to(1-\sqrt1)^2=0$ 几乎必然。对应的局部符号为 $2(1-u)+2(1-u)\cos\theta$，$\theta=\pi$ 时取零；在 $u=1$ 任何角度都给零。逐维正定不要求谱边离零有固定距离。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

最终 $p>m$ 时，$G$ 几乎必然秩为 $m$，所以 $G^*G/m$ 有 $p-m$ 个零，比例趋于 $1-1/\gamma$。$G^*$ 是 $p\times m$ 的同型标准高斯窄阵，按其行数归一，$GG^*/p$ 的经验谱趋于 $\mu_{1/\gamma}$。它的正特征值与 $G^*G/m$ 的正特征值相差因子 $p/m$：后者等于前者乘 $p/m$。因此给定取的是正特征值时，极限为把 $\mu_{1/\gamma}$ 通过 $x\mapsto\gamma x$ 推前的测度；全谱极限再以权重 $1/\gamma$ 混合这个正谱律、以权重 $1-1/\gamma$ 混合零点原子，与第五章的 $\mu_\gamma$ 表达相符。

</div>

## 第五十六章

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

写 $a_j=\xi_j$、$b_j=\bar b_j+\zeta_j$，则 $\operatorname{Tr}(J_n^2)=\sum_j\xi_j^2+2\sum_{j<n}(\bar b_j+\zeta_j)^2$。一次项为 $4\sum_{j<n}\bar b_j\zeta_j$。因此
$$
T_n(x^2)-L_n(x^2)=\sum_j(\xi_j^2-\mathbb E\xi_j^2)+2\sum_{j<n}(\zeta_j^2-\mathbb E\zeta_j^2).
$$
各项独立，所以方差等于各方差之和（第二组乘四），而每个平方的方差不超过相应第四矩 $O(n^{-2})$，总和是 $O(n^{-1})$。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

一阶多项式有 $A_x=1,B_x=0$。由于 $(x^3)'=3x^2$，用 $x=2\sqrt{1-u}\cos\theta$ 代入得 $A_h=6(1-u)$、$B_h=0$，分别用了 $\cos^2\theta$ 的平均 $1/2$ 与 $\cos^3\theta$ 的平均零。于是
$$
C(x,h)=\frac2\beta\cdot6\int_0^1(1-u)\,du=\frac6\beta,
\qquad C(h,h)=\frac2\beta\cdot36\int_0^1(1-u)^2\,du=\frac{24}\beta.
$$
联合极限为高斯但交叉协方差不为零，故不独立。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

角平移 $\theta\mapsto\theta+\pi$ 使局部变量和乘在 $B$ 上的 $\cos\theta$ 都换号。若 $f$ 为偶多项式，则导数为奇函数，故 $A_f$ 的被积函数换号，平均为零。若 $f$ 为奇多项式，则导数为偶函数，故 $B_f$ 的整个被积函数换号，平均为零。由此奇、偶两种迹的 (56.3) 被积交叉项恒零，而其共同极限为高斯，故分量独立；这不要求有限维的两个统计独立。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

对 $\beta=1$，两个迹的极限方差为 $2,4$，交叉项为零（奇偶），所以线性组合收敛到均值为零、方差为 $2a^2+4b^2$ 的正态。若这一方差为零，理解为零处的点质量。第五十章练习 50.5 给 $\mathbb E\operatorname{Tr}H^2=n+1$，改成减 $n$ 等于在原组合上加常数 $b$，因此极限平均值变成 $b$，方差不变。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

由练习 56.2 与线性性，$h=x^3-3x$ 的局部系数为 $A_h=6(1-u)-3$、$B_h=0$。因此 $C(x,h)$ 由 $6/2-3=0$ 得零；但
$$
C(h,h)=\frac2\beta\int_0^1 (6(1-u)-3)^2\,du
=\frac2\beta(12-18+9)=\frac6\beta.
$$
消去交叉项只是去掉对常数局部系数的投影，非零的剩余位置曲线依然有平方范数，所以仍有高斯波动。

</div>

## 第五十七章

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

定义给 $L_0=Q_0=1$、$L_1=2s-1$，以及 $Q_1=s^{-1}(s^3-s^2)'=3s-2$。因此
$$
\int_0^1 L_1^2\,ds=4/3-2+1=1/3,\qquad
\int_0^1 sQ_1^2\,ds=9/4-4+2=1/4.
$$
交叉项分别为 $\int_0^1(2s-1)\,ds=0$ 与 $\int_0^1s(3s-2)\,ds=1-1=0$，正好是 (57.2) 的两种权。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

$P_2=x^2-2$，$P_4=x^4-4x^2+2$，所以 $x^2=P_2+2$、$x^4=P_4+4P_2+6$。常数不参与波动；由 (57.3)，
$$
C(x^4,x^4)=\frac2\beta(4+4^2\cdot2)=\frac{72}\beta,\qquad
C(x^4,x^2)=\frac2\beta(4\cdot2)=\frac{16}\beta .
$$
$P_4$ 与 $P_2$ 的波动解耦，但 $x^4$ 还含有 $4P_2$，两个幂函数仍共享这个模态。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

设模态极限为相互独立的 $Z_1,Z_3$，方差分别为 $2/\beta,6/\beta$。由线性映射，$(X_n,Y_n)$ 共同趋于 $(Z_1+Z_3,Z_1-Z_3)$，其协方差阵为
$$
\frac1\beta\begin{pmatrix}8&-4\\-4&8\end{pmatrix}.
$$
差和组合的交叉协方差等于两模态方差之差，而二者方差不相等，因此 $X,Y$ 不独立。原模态独立不代表所有非正交的重组也独立。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

$P_1'=1$，给 $A_{P_1}=1,B_{P_1}=0$。$P_3'=3x^2-3$；局部角平均给 $A_{P_3}=6(1-u)-3$，再乘 $\cos\theta$ 的角平均为零，故 $B_{P_3}=0$。$A_{P_3}$ 的积分为零，平方积分为三。因此 (56.3) 给 $C(P_1,P_3)=0$、$C(P_1,P_1)=2/\beta$、$C(P_3,P_3)=6/\beta$，与定理 57.3 一致。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

在 $[0,\pi]$ 上，$2\cos\theta\in[-2,0]$ 对应 $\theta\in[\pi/2,\pi]$。因此
$$
c_k(f)=\frac1\pi\left[\frac{\sin(k\theta)}{k}\right]_{\pi/2}^\pi
=-\frac{\sin(k\pi/2)}{\pi k}.
$$
偶 $k$ 的系数为零，奇 $k$ 的模为 $1/(\pi k)$，故形式方差级数为 $(1/\pi^2)\sum_{k\text{ 奇}}1/k$，发散。定理 57.3 只适用于固定有限个模式，不能交换多项式截断阶次与矩阵维数极限；这道计算甚至表明按固定常数量级方差延伸公式不合适。但它没有单独确定真实计数的方差量级或极限分布。

</div>

## 第五十八章

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

由独立性，$\operatorname{Var}(F)=\sum_i\operatorname{Var}(f_i(X_i))$。换掉 $X_i$ 只改变第 $i$ 项，因此
$$
\tfrac12\mathbb E|F(X)-F(X^{(i)})|^2
=\tfrac12\mathbb E|f_i(X_i)-f_i(X_i')|^2
=\operatorname{Var}(f_i(X_i)).
$$
所以求和取等。一般非加和的 $F$ 在固定过去坐标后，用 Jensen 把后续坐标上的平均移过平方；如果这个差依赖这些后续坐标，两者就可能严格不同。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

$A$ 的两个特征值为 $|t|,-|t|$，而 $B$ 的两个特征值为零。于是 $\operatorname{Tr}f(A)-\operatorname{Tr}f(B)=2|t|=\|A-B\|_1$，而 $f$ 的 Lipschitz 常数为一。$A-B$ 的迹为零，原因是一个谱点向正方向移动而另一个向负方向移动；普通迹抵消了这两次移动，所以不能在 (58.1) 中用它替代迹范数。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

两函数在 $[-3,3]$ 上相等，在谱越界事件上，迹差绝对值用 $C n(1+\|J_n\|^4)$ 上界。由 (58.5)，坏事件概率至多 $4n e^{-\beta n/36}$。推论 58.4 证明的统一算子范数十六阶矩与 Cauchy–Schwarz 给
$$
\mathbb E\big|\operatorname{Tr}J_n^4-\operatorname{Tr}g(J_n)\big|^2
\le C_\beta n^{5/2} e^{-\beta n/72}\to0.
$$
因此两种迹的均方差都消失；中心化差的均方更不超过这个上界。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

两函数的 Lipschitz 常数都是一，故方差上界均为 $18/\beta$。对 $f(x)=x$，谱迹等于 $\sum_j a_j$，独立对角元给精确方差 $2/\beta$，其本身就是中心正态。对 $|x|$，方差控制只说明围绕精确均值的波动规模不大，未确定方差极限或特征函数；而且它在零点不可微，不能直接使用下一章的连续导数近似。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

中心化是线性的，故 $T_n(f)-T_n(g)=T_n(f-g)$；用 (58.3) 得 $\|T_n(f)-T_n(g)\|_{L^2}\le\sqrt{18/\beta}\,\epsilon$。如果差是常数 $c$，则两个未中心化迹相差 $nc$，但其期望也相差同一个数，中心化差恒为零。这恰好符合差函数的 Lipschitz 常数为零。

</div>

## 第五十九章

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

正弦函数全轴有界、光滑，符合定理条件。$F'(\theta)=-2t\sin\theta\cos(2t\cos\theta)$，故
$$
\sum_{k\ge1}k^2 c_k(f)^2
\le\frac{4t^2}{4\pi}\int_0^{2\pi}\sin^2\theta\,d\theta=t^2.
$$
因此 (59.3) 的极限方差不超过 $2t^2/\beta$，其中使用 $k\le k^2$。当 $t=0$ 函数恒为零，此时上界与真实方差都是零。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

$f$ 为偶函数且在整实轴平滑有界。将 (59.2) 的积分变量换为 $\pi-\theta$，$f(2\cos\theta)$ 不变，而 $\cos(k\theta)$ 乘上 $(-1)^k$，故所有奇数 $k$ 的系数为零。一次迹的函数 $x=P_1$ 只有 $k=1$ 模态非零，于是 (59.3) 的交叉协方差为零，定理 59.2 的联合高斯结论给两者在极限中独立。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

由 $t=r+r^{-1}$ 及 $0<r<1$，$t=5/2$ 对应 $r=1/2$，$t'=10/3$ 对应 $r'=1/3$。两个方差分别为
$$
-\frac2\beta\log(1-1/4)=\frac2\beta\log(4/3),
\qquad -\frac2\beta\log(1-1/9)=\frac2\beta\log(9/8),
$$
交叉协方差为 $-(2/\beta)\log(1-1/6)=(2/\beta)\log(6/5)$。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

两函数满足 (58.6)，其未中心化迹差趋零于 $L^2$，由 Cauchy–Schwarz，期望差的绝对值也趋零。$\log|t-x|$ 虽在谱外无穷远只按对数增长，却在有限点 $x=t$ 附近无界，不能由统一的多项式增长上界控制所有 $x$。因此坏事件上的迹差没有推论 58.4 用到的多项式矩上界。要比较原始对数的期望，必须估计罕见特征值过分靠近 $t$ 时的对数贡献。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

令 $r=r(t)$。第一函数的系数为 $-r^k/k$；第二函数是在 $x\mapsto-x$ 后得到的读数，因此由 $\theta\mapsto\pi-\theta$，其系数为 $-(-r)^k/k$。所以极限协方差是
$$
\frac2\beta\sum_{k\ge1}\frac{(-r^2)^k}{k}
=-\frac2\beta\log(1+r^2)<0 .
$$
负号来自奇数模态在反射下改变符号；所有模态绝对可和，求和后的负值并不是对两项误差大小的假设。

</div>

## 第六十章

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

令 $v=1-u$。若 $u<1$，$B_i^2$ 的 Gamma 形状为 $\alpha v$、尺度为 $1/\alpha$，故期望为 $v$、方差为 $v/\alpha$，由二阶矩等于方差加均值平方得
$$
\mathbb E B_i^4=v^2+v/\alpha.
$$
当 $u=1$，$v=0$，这三个式子都退化为零，与所约定的 $B_i=0$ 相符。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

长度二的三条回路是 $(0,0)$、$(1,-1)$、$(-1,1)$，这里括号表示两步的位移。第一条贡献 $\mathbb E A_0^2=1/\alpha$，另外两条各贡献一个边平方的期望 $1-u$。所以 $M_2(\alpha,u)=1/\alpha+2(1-u)$，再积分得 $m_2(\alpha)=1+1/\alpha$，比冻结半圆的第二矩一大出 $1/\alpha$。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

在指定参数下，$a_j\sim\mathcal N(0,1/\alpha)$，故 $\operatorname{Var}(a_j^2)=2/\alpha^2$。$b_j^2$ 具有形状 $\alpha(1-j/n)$、尺度 $1/\alpha$，其方差为 $(1-j/n)/\alpha$。由全部条目相互独立，
$$
\operatorname{Var}\left(\frac1n\operatorname{Tr}J_n^2\right)
=\frac{1}{n^2}\left(\frac{2n}{\alpha^2}+\frac4\alpha\sum_{j=1}^{n-1}(1-j/n)\right)
=\frac2{\alpha^2n}+\frac{2(n-1)}{\alpha n^2}.
$$
这个精确方差趋零于 $O(n^{-1})$；若直接将 Chebyshev 给出的同阶概率上界逐项求和，不足以推出几乎必然收敛，这也是正文另外控制第四矩的理由。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

取 $c_0=1/(2eC^2)$。由 $r!\ge(r/e)^r$ 与非负项单调收敛，
$$
\mathbb E e^{c_0X^2}
=1+\sum_{r\ge1}\frac{c_0^r\mathbb EX^{2r}}{r!}
\le 1+\sum_{r\ge1}(c_0eC^2)^r=2.
$$
Markov 不等式给 $\mathbb P(|X|>x)\le 2e^{-c_0x^2}$（$x\ge0$）。这个界从全部偶次矩获得，不需要先假设密度或紧支撑。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

闭路中每条边都被穿越偶数次，因而奇数长度的总停留步数必为奇数。于是至少有一个顶点处停留次数为奇数，其中心高斯权的对应矩为零。由不同时空坐标的独立性，整条路径的期望也为零。因此 (60.2) 给全部奇数阶矩为零。若将 $\nu_\alpha$ 作反射 $x\mapsto-x$，偶矩保留、奇矩仍零，反射后具有完全相同的矩。定理 60.3 的唯一性即说明反射测度等于原测度。

</div>

## 第六十一章

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

$u=1$ 时全部边权为零。因此只有完全停在原点的路径有非零贡献，$M_2(\alpha,1)=\mathbb EA_0^2=1/\alpha$，$M_4(\alpha,1)=\mathbb EA_0^4=3/\alpha^2$。这些是端点位置的局部矩；全谱极限还要对 $0\le u\le1$ 做位置积分，其他位置的边权不为零，所以结果分别是 $1+1/\alpha$ 与 $2+5/\alpha+3/\alpha^2$。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

由 (61.1) 得
$$
\frac{m_4}{m_2^2}=\frac{2\alpha^2+5\alpha+3}{(\alpha+1)^2}
=\frac{(2\alpha+3)(\alpha+1)}{(\alpha+1)^2}
=2+\frac1{\alpha+1}.
$$
对 $\alpha>0$ 它严格递减，导数为 $-1/(\alpha+1)^2$。当 $\alpha\downarrow0$ 时趋三，当 $\alpha\to\infty$ 时趋二。这个结论只比较一个矩，并不推出分布函数逐点随参数单调。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

将每步权乘 $\sqrt\alpha$，就把六步总权乘 $\alpha^3$。若走过某条边，则该边穿越次数为正偶数 $2r$，缩放边权的对应矩是 $(\alpha v)_r$，在 $\alpha\downarrow0$ 时对 $v\in[0,1]$ 一致趋零；其他缩放矩都保持有界。因此每条动过的路径均消失，有限路径求和再对位置积分也趋零。唯一的纯停留路径给标准正态的六阶矩 $5\cdot3\cdot1=15$。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

所有路径的期望权非负：高斯的奇次矩为零、偶次矩非负，而连接元非负。故删去含停留步的路径只给下界。余下的 $2r$ 步闭路数为 $\binom{2r}r$。若一条边出现 $2s$ 次，其期望权为 $\prod_{l=0}^{s-1}(v+l/\alpha)\ge v^s$；各边的 $s$ 之和为 $r$，所以每条路径的期望权至少为 $v^r$。对位置积分，$\int_0^1 v^r\,dv=1/(r+1)$，得到所述不等式。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

令 $Y_\alpha=\sqrt\alpha X_\alpha$。任给 $\epsilon>0$，最终有 $\sqrt\alpha R\le\epsilon$，因此
$$
\limsup_{\alpha\downarrow0}\nu_\alpha([-R,R])
=\limsup_{\alpha\downarrow0}\mathbb P(|Y_\alpha|\le\sqrt\alpha R)
\le\mathbb P(|Z|\le\epsilon),
$$
其中 $Z\sim\mathcal N(0,1)$，最后一步用定理 61.3 的弱收敛及闭集上界。令 $\epsilon\downarrow0$，右侧趋零。故每个固定有界区间的质量都趋零，分布族不紧。另一方面，测度 $(1-1/n)\delta_0+(1/n)\delta_n$ 的二阶矩等于 $n$ 但仍弱收敛到 $\delta_0$，说明二阶矩发散本身不能证明不紧。

</div>

## 第六十二章

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

令 $a=1-u,b=\gamma-u$。$X_i,Y_{i-1}$ 独立，故 $A_i$ 的均值为 $a+b$，方差为 $(a+b)/\alpha$。由于 $C_i^2=X_iY_i$，独立性给它的均值 $ab$。但是 $C_i^2$ 与 $A_i=X_i+Y_{i-1}$ 共享随机的 $X_i$，并不由两套互不相交的原始变量构成；当 $u<\gamma$ 时练习 62.4 算出的正协方差还将直接证明它们不独立。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

在 $u=\gamma$，所有 $Y_i$ 为零，故所有连接权 $C_i$ 为零，只有满程停在一个顶点的路径可以贡献。若 $\gamma<1$，$X_i$ 是形状 $\alpha(1-\gamma)$、尺度 $1/\alpha$ 的 Gamma 变量，于是
$$
H_k(\alpha,\gamma,\gamma)=\alpha^{-k}(\alpha(1-\gamma))_k .
$$
若 $\gamma=1$，所有 $X_i,Y_i$ 均为零，所以 $k\ge1$ 的局部矩全为零，$H_0=1$。这只是位置积分中的端点信息；其余位置的权一般非零，整个谱极限没有因此退化，例如一阶矩由下章算得始终为一。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

对角与连接平方变量有共同尺度 $2/(m\beta_m)=1/\alpha_m$，故它们的独立和仍为 Gamma。由于 $\operatorname{Tr}S_m=\sum_{j=1}^p x_j^2+\sum_{j=1}^{p-1} y_j^2$，其形状总和为
$$
\frac{\beta_m}2\left[pm-\frac{p(p-1)}2+\frac{p(p-1)}2\right]
=p\alpha_m.
$$
因此迹服从形状 $p\alpha_m$、尺度 $1/\alpha_m$ 的 Gamma 分布。除以 $p$ 后，形状保持、尺度变为 $1/(p\alpha_m)$，得到归一化迹的均值为一、方差为 $1/(p\alpha_m)$。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

由于 $Y_{i-1}$ 独立于 $(X_i,Y_i)$，它与 $C_i^2$ 的协方差为零。因此
$$
\operatorname{Cov}(A_i,C_i^2)=\operatorname{Cov}(X_i,X_iY_i)
=\mathbb E Y_i\operatorname{Var}(X_i)=\frac{(1-u)(\gamma-u)}\alpha.
$$
当 $u<\gamma\le1$ 时为正，故这两个权不独立。当 $u=\gamma$ 时 $Y_i=0$，边平方恒零，公式仍给零；不能把非退化位置的依赖关系不加区别地延续到边界。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

取 $c=1/(2eC)$，由 $k!\ge(k/e)^k$ 和非负项单调收敛得 $\int e^{cx}\,d\mu(x)\le1+\sum_{k\ge1}2^{-k}=2$。于是 $\mu([R,\infty))\le2e^{-cR}$。本题的矩界只保证普通指数矩，不保证平方指数矩。例如速率一的指数分布的第 $k$ 矩为 $k!\le k^k$，但它的 $\int e^{c'x^2}\,d\mu(x)$ 对每个 $c'>0$ 都发散，因无穷远处 $c'x^2-x$ 以正二次项为主。

</div>

## 第六十三章

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

令 $w=u-\gamma/2$，在 $[-\gamma/2,\gamma/2]$ 上均匀。$\mathbb Ew=\mathbb E w^3=0$、$\mathbb E w^2=\gamma^2/12$。由 $s=1-2w$，有 $\mathbb E s^3=1+12(\gamma^2/12)=1+\gamma^2$。又 $ab=\gamma/2-\gamma^2/4-w+w^2$，乘 $s$ 后积分，奇次项消失，剩下 $\gamma/2-\gamma^2/4+3(\gamma^2/12)=\gamma/2$。故冻结权的三阶矩为 $\mathbb E(s^3+6abs)=1+3\gamma+\gamma^2$，正是 (63.1) 随 $\alpha\to\infty$ 的极限。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

代入 (63.1) 得 $h_1=1,h_2=1+1/2+1/2=2$，以及
$$
h_3=1+3/2+1/4+3(3/2)/2+2/4=11/2.
$$
而从第四章的 MP 矩公式，$\mu_{1/2}$ 的对应三矩为 $1,3/2,11/4$。两个谱的一阶矩相同，但二阶矩和三阶矩均不同，因此不是同一个概率分布。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

对非负 $x$，有 $x=(x-R)_++\min(x,R)$。后者是非负支撑上的有界连续函数，在零点取零。由定理 63.4 的弱收敛，$\int\min(x,R)\,d\nu_{\alpha,\gamma}\to0$。但 $\int x\,d\nu_{\alpha,\gamma}=1$，所以所求积分趋一。定理同时给 $\nu_{\alpha,\gamma}((R,\infty))\to0$，而 $(x-R)_+$ 在那里可以任意大，这部分趋零的概率质量仍携带几乎全部一阶矩。两个读数衡量的是不同的量。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

该阵的特征值为 $2,0$，故 $\operatorname{Tr}S^{1/2}=\sqrt2$；两对角均为一，(63.2) 的右边是二，严格大于左边。对极限谱，用 (63.3) 的 $r=1/2$ 得 $\int\sqrt x\,d\nu_{\alpha,\gamma}\le C\sqrt\alpha$。于是
$$
\nu_{\alpha,\gamma}([\epsilon,\infty))
\le \epsilon^{-1/2}C\sqrt\alpha
$$
对充分小的 $\alpha$ 成立，固定正阈值下的质量上界为 $O(\sqrt\alpha)$。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

定理 63.2 对每个固定的有限正 $\alpha$ 给出无上界支撑，即对任意有限 $L$，$(L,\infty)$ 内的谱质量都为正；特别不存在以 MP 上端为界的有限支撑。它的另一结论是参数变化的弱极限为 $\mu_\gamma$，该极限的支撑在第五章已证为 $[(1-\sqrt\gamma)^2,(1+\sqrt\gamma)^2]$。例如任取严格大于 MP 上端的 $R$，由闭集弱收敛上界，$\limsup_{\alpha\to\infty}\nu_{\alpha,\gamma}([R,\infty))=0$；这不要求每个有限 $\alpha$ 时的相同质量已经为零。

</div>

## 第六十四章

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

迹增加一，故 $\mu_2=3-\mu_1$；严格交错要求 $0<\mu_1<2<3-\mu_1$，等价于 $0<\mu_1<1$。若强度为任意 $\theta>0$，则 $\mu_2=2+\theta-\mu_1$，两条上界变为 $\mu_1<2$ 与 $\mu_1<\theta$，因此全部可能的开区间为 $(0,\min(2,\theta))$。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

$P_\lambda(z)=z(z-2)$、$P_\mu(z)=(z-1/2)(z-5/2)$，且 $P_\lambda'(0)=-2$、$P_\lambda'(2)=2$。由 (64.2)，
$$
t_1=-\frac{( -1/2)(-5/2)}{-2}=\frac58,
\qquad t_2=-\frac{(3/2)(-1/2)}{2}=\frac38.
$$
二者均为正，和为一，故单位强度下方向的平方权就是 $(5/8,3/8)$；只由特征值并不能确定方向向量的相位或符号。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

取 $\kappa=1$，用 (64.5) 化简为 $\Delta(\mu)/\Delta(\lambda)$，因为 $\theta=1,n=2$。练习 64.1 给 $\mu_2=3-\mu_1$，于是自由坐标密度为 $f(x)=(3-2x)/2$，$0<x<1$，外部为零。其积分是 $3/2-1/2=1$。再乘 $x$ 积分，得到 $\mathbb E\mu_1=3/4-1/3=5/12$。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

直接相减，
$$
\det\!\begin{pmatrix}(\mu_1-\lambda_1)^{-1}&(\mu_2-\lambda_1)^{-1}\\(\mu_1-\lambda_2)^{-1}&(\mu_2-\lambda_2)^{-1}\end{pmatrix}
=\frac{(\mu_1-\lambda_2)(\mu_2-\lambda_1)-(\mu_1-\lambda_1)(\mu_2-\lambda_2)}
{\prod_{i,j}(\mu_j-\lambda_i)}.
$$
分子化简为 $-(\lambda_2-\lambda_1)(\mu_2-\mu_1)$，故绝对值恰为所需两个 Vandermonde 的乘积除以四个距离绝对值的乘积。等式不要求对有序根另作正负选择，只要求分母不为零。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

令负扰动后的谱为 $\nu_1<\cdots<\nu_n$。对 $-A$ 添加同一方向的正扰动，原谱是 $-\lambda_n<\cdots<-\lambda_1$，新谱是 $-\nu_n<\cdots<-\nu_1$。应用 (64.1) 再将整个次序反转，得到
$$
\nu_1<\lambda_1<\nu_2<\lambda_2<\cdots<\nu_n<\lambda_n,
\qquad\sum_i(\nu_i-\lambda_i)=-\theta.
$$
所以新的最大特征值严格小于原最大值；严格性来自全部方向权均为正，负强度本身不足以在某些权为零时保证严格移动。

</div>

## 第六十五章

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

用 $(w_1,\ldots,w_{n-1},\theta)$ 作自由变量，前 $n-1$ 个 $t_i=\theta w_i$，最后一个 $t_n=\theta(1-\sum_{i<n}w_i)$。将导数矩阵最后一行换成所有行之和，则最后一行为 $(0,\ldots,0,1)$，其余关于 $w$ 的方块为 $\theta I_{n-1}$，所以绝对 Jacobian 为 $\theta^{n-1}$。乘原密度后得到
$$
\frac{\theta^{n\kappa-1}e^{-\theta/\tau}}{\tau^{n\kappa}\Gamma(n\kappa)}
\cdot \frac{\Gamma(n\kappa)}{\Gamma(\kappa)^n}\prod_iw_i^{\kappa-1}.
$$
两个归一因子定义在乘积域上，分别对应 Gamma$(n\kappa,\tau)$ 与参数皆为 $\kappa$ 的 Dirichlet 分布，因此二者相互独立。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

第一种阶梯矩阵是 $\bigl(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\bigr)$，行列式为一，对应 $0<1/2<1<3$。第二种阶梯矩阵各元素均为一，两行相同，行列式为零；原谱两点之间的区间没有任何新谱点，违反严格交错，所以不可能一步到达。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

两端的 Vandermonde 都是一。$k_2(x,y)=(y-x)e^{-(y-x)}$ 在 $y>x$ 时成立，于是两步密度为
$$
\det\begin{pmatrix}2e^{-2}&3e^{-3}\\e^{-1}&2e^{-2}\end{pmatrix}
=4e^{-4}-3e^{-4}=e^{-4}.
$$
然而 $x=(0,1)$ 到 $z=(2,3)$ 不满足单步交错，由练习 65.2 单步密度为零。中间层允许改变两次交错，因此这些终点两步可达。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

设中间谱为 $u=(u_1,u_2)$。两次严格交错给 $0<u_1<1<u_2$ 和 $u_1<2<u_2<3$。合起来正是 $u_1\in(0,1),u_2\in(2,3)$，为面积一的矩形。由推论 65.4，中间谱条件于端点时在这个矩形上均匀，即两个坐标独立均匀。两步路径密度的中间 Vandermonde 消去，总指数为 $\exp[-(2+3-0-1)]=e^{-4}$，两端 Vandermonde 比为一，乘区域面积一后得到 $e^{-4}$，与转移核一致。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

每次矩阵添加 $gg^*$，迹增加 $\|g\|^2$，含有 $n$ 个相互独立的尺度 $\tau$ 指数平方模。$q$ 次增加来自彼此独立的向量，故总迹增加量是 $nq$ 个共同尺度的指数变量之和，即 Gamma$(nq,\tau)$，均值为 $nq\tau$。知道总和的分布并不能推出各坐标变化的独立性；有序谱增量受到相邻谱点交错的约束，并且 (65.4) 的行列式、Vandermonde 结构正体现了其联合耦合。

</div>

## 第六十六章

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

$q=3,\tau=1$ 给 $k_3(0,y)=y^2e^{-y}/2$（$y>0$），其关于初始点参数的一阶导数在零点为 $(y^2/2-y)e^{-y}$。对 $0<y_1<y_2$，两行的行列式为
$$
\det\begin{pmatrix}
y_1^2e^{-y_1}/2&y_2^2e^{-y_2}/2\\
(y_1^2/2-y_1)e^{-y_1}&(y_2^2/2-y_2)e^{-y_2}
\end{pmatrix}
=\tfrac12 e^{-y_1-y_2}y_1y_2(y_2-y_1).
$$
再乘外部的 $\Delta(y)=y_2-y_1$，得到 $\tfrac12 e^{-y_1-y_2}y_1y_2(y_2-y_1)^2$，恰与 (66.3) 中 $n=2,q=3$ 的常数 $[0!2!1!1!]^{-1}=1/2$ 相符。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

第一组重数为二，第二组为一，所以 $C_a=(b-a)^2$。三个函数行依次是 $k_3(a,y)$、$\left.\partial_x k_3(x,y)\right|_{x=a}$、$k_3(b,y)$。第二行来自两个趋于 $a$ 的节点的一阶差商，组内 Vandermonde 只含一次差因子；二阶导数必须由三个节点的二阶差商才产生，因此不能用它替代这里的第二行。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

若某个 $y_j<a_1$，则所有函数 $f_{l,r}(y_j)$ 均为零：$k_q(x,y_j)$ 在每个 $a_l$ 的某个邻域中恒为零，所以所用导数也为零。密度行列式对应列全零，因而该区域密度为零。独立地，添加的矩阵为 $\sum g_i g_i^*\ge0$，对任意单位向量 $v$，其 Rayleigh 商使 $v^*(A+\sum g_i g_i^*)v\ge v^*Av\ge a_1$；取最小值即新最小特征值不低于 $a_1$。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

由 $u_j=\tau z_j$，$\Delta(u)^2=\tau^{n(n-1)}\Delta(z)^2$，且 $\prod_i u_i^{q-n}=\tau^{n(q-n)}\prod_i z_i^{q-n}$。全维 Lebesgue 体积乘 $\tau^n$，指数改为 $e^{-\sum_i z_i}$。连同原常数的 $\tau^{-nq}$，总幂为 $-nq+n(n-1)+n(q-n)+n=0$，所以积分保持不变。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

从零阵开始的结果是 $GG^*$，其中 $G$ 是以全部添加向量为列的 $n\times q$ 矩阵，故秩至多为 $q$。矩阵半正定，因此至少有 $n-q$ 个特征值恰为零。这些谱坐标所组成的集合在 $\mathbb R^n$ 中位于含固定零坐标的低维子空间，Lebesgue 测度为零，而真实概率为一。故不能以关于 $n$ 维 Lebesgue 测度的密度描述此分布；应分离固定零谱与剩余的正谱。

</div>

## 第六十七章

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

由 $p_1=1,p_2=x$，而从 $a_j$ 出发的 Gamma 增量均值为 $q\tau$，
$$
M=\begin{pmatrix}1&1\\a_1+q\tau&a_2+q\tau\end{pmatrix},\qquad
\det M=a_2-a_1.
$$
两列的平移相同，行列式中这个共同增量消去；这就是有限维归一化中 Vandermonde 因子只依赖初始谱的最简单例子。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

$f_1(y)=e^{-y}\mathbf1_{\{y>0\}}$，$f_2(y)=e^{-(y-1)}\mathbf1_{\{y>1\}}$。练习 67.1 给 $M=\bigl(\begin{smallmatrix}1&1\\1&2\end{smallmatrix}\bigr)$，故 $M^{-1}=\bigl(\begin{smallmatrix}2&-1\\-1&1\end{smallmatrix}\bigr)$。所以
$$
K(x,y)=(2-x) f_1(y)+(x-1) f_2(y).
$$
这个具体矩阵的逆恰好对称；但公式的推导仍以 (67.1) 的下标顺序为准，不能从这个例子推断一般逆矩阵可转置而不改变核。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

只有一个函数 $p_1(x)=1$ 与 $f_1(x)=k_q(a,x)$，故 $M=(1)$。式 (67.1) 化为 $K(x,y)=k_q(a,y)$，而一阶相关密度为 $K(x,x)=k_q(a,x)$，其积分为一。这正表示唯一谱点为 $a+G$，其中 $G$ 具有形状 $q$、尺度 $\tau$ 的 Gamma 分布。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

严格交错给 $0<y_1<1<y_2$，所以 $N_A=1$ 几乎必然。在 $A$ 上，$f_2=0$，且 $\int_0^1 f_1=1-e^{-1}$，$\int_0^1 xf_1=1-2e^{-1}$，得到
$$
M_A=\begin{pmatrix}1-e^{-1}&0\\1-2e^{-1}&0\end{pmatrix},
\qquad M^{-1}M_A=\begin{pmatrix}1&0\\-e^{-1}&0\end{pmatrix}.
$$
所以 $\det(I+(z-1)M^{-1}M_A)=z$，正是常数计数一的生成函数。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

这两个位置均在 $(0,1)$，因而第二函数为零。由练习 67.2，
$$
K(1/2,1/5)=\tfrac32e^{-1/5},
\qquad K(1/5,1/2)=\tfrac95e^{-1/2}.
$$
二者比值为 $(5/6)e^{3/10}>1$（因为 $e^{3/10}>1+3/10>6/5$），所以不相等；两值为实数，也不互为所需相等的复共轭。引理 67.2 已独立证明该核幂等，因此此例直接说明幂等不保证自伴对称。

</div>

## 第六十八章

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

取 $r=(1,0)^{\mathsf T}$。设 $l^*=(1,b)$，则 $l^*T=(z_1,a+bz_2)$，与 $z_1l^*$ 比较得 $b=a/(z_1-z_2)$。由首分量一可知 $l^*r=1$，因而
$$
O_1=1+|a|^2/|z_1-z_2|^2.
$$
没有使用 $a$ 的随机性；只有在令 $a$ 为标准复高斯变量时才得到指数乘积的二阶特例。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

由定理 68.2，$O_1=1+E/d^2$ 依分布，其中 $E$ 为率一指数变量。因此 $x<1$ 时生存概率为一，$x\ge1$ 时为 $\exp[-d^2(x-1)]$。指数变量均值、方差均为一，故 $\mathbb E[O_1\mid z]=1+d^{-2}$，$\operatorname{Var}(O_1\mid z)=d^{-4}$。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

习题 68.1 给出 $r=(1,0)^{\mathsf T}$、$l=(1,-3)^{\mathsf T}$。范数乘积为 $\sqrt{10}$。取 $E=lr^{\mathsf T}/\sqrt{10}$，即
$$
E=\frac1{\sqrt{10}}\begin{pmatrix}1&0\\-3&0\end{pmatrix}.
$$
该秩一矩阵算子范数一，且 $l^{\mathsf T}Er=\sqrt{10}$，恰取到命题 68.1 的上界。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

归一化谱中两个距零的间隔均一，而未缩放谱的相应间隔均为 $\sqrt3$。故两独立因子均为 $1+E_j/3$，单因子均值 $4/3$、二阶矩 $1+2/3+2/9=17/9$。相乘得到条件均值 $16/9$ 和条件二阶矩 $289/81$。尺度因子来自未缩放 Schur 条目方差一，而归一化后该方差为 $1/3$。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

固定谱时令 $Y=\prod_{j=3}^n(1+a_jE_j)$，$Y\ge1$，且与 $E_2$ 独立。当 $n=2$ 时取 $Y=1$。给定 $Y$ 的方差为 $Y^2a_2^2>0$，取期望后使用全方差公式，得条件方差至少为 $a_2^2>0$。固定谱的一切 $a_j$ 都有限，所以二阶矩有限；然而 $a_j$ 随谱变化而可能趋于无穷，不能交换为一个不依赖谱的有限上界。必须重新检查对谱差的积分。

</div>

## 第六十九章

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

二阶时 $U=O_1^{-1}$ 的密度为 $2u$，$0<u<1$，故 $x\ge1$ 时 $\Pr(O_1>x)=\Pr(U<1/x)=x^{-2}$，$x<1$ 时为一。对生存函数取负导数可知密度为 $2x^{-3}\mathbf1_{\{x>1\}}$，其积分为一且没有端点原子。均值为 $\int_1^\infty 2x^{-2}\,dx=2$。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

对任意 $s\ge0$，$\mathbb E U_k^s=\int_0^1 ku^{k-1+s}\,du=k/(k+s)$。独立性给出
$$
\mathbb E O_1^{-s}=\prod_{k=2}^n\frac{k}{k+s}
=\frac{\Gamma(2+s)\Gamma(n+1)}{\Gamma(2)\Gamma(n+1+s)}.
$$
用总 Beta 密度独立计算也得到 $n(n-1)\mathrm B(2+s,n-1)$，与该式相等；负次重叠矩均存在。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

$n=3$ 时 $U$ 的密度 $6u(1-u)$，积分到 $1/x$ 得 $\Pr(O_1>x)=3x^{-2}-2x^{-3}$（$x\ge1$）。根据非负随机变量尾积分公式，
$$
\mathbb E O_1^2=2\int_0^\infty x\Pr(O_1>x)\,dx.
$$
在 $x\ge1$ 的部分，被积函数 $6/x-4/x^2$ 的积分发散，故二阶矩无穷。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

对密度、第一矩和第二矩分别乘 $w^s$，用 $a=1/w$ 换元，得到
$$
\int_0^\infty w^{s-3} e^{-1/w}\,dw=\int_0^\infty a^{1-s}e^{-a}\,da.
$$
取 $s=0$ 得 Gamma$(2)$ 积分一，取 $s=1$ 得率一指数积分一；$s=2$ 时在 $0<a<1$ 上被积函数至少为 $e^{-1}/a$，导致发散。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

在 $n=2$ 的圆心条件下，剩余半径平方 $G_2$ 密度为 $g e^{-g}$，且 $O_1=1+E/G_2$ 依分布，$E$ 与 $G_2$ 独立。对任意固定 $g>0$，条件二阶矩 $1+2/g+2/g^2$ 有限；但整体二阶矩为非负积分
$$
\int_0^\infty (1+2/g+2/g^2)g e^{-g}\,dg
\ge 2e^{-1}\int_0^1\frac{dg}{g}=\infty.
$$
问题发生在径向量趋于零处。定理 69.2 是在保留并平均该小间距随机性的条件版本中成立的。

</div>

## 第七十章

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

令 $s=|z|^2$，矩阵为
$$
M_2=\begin{pmatrix}s+2&-z\\-\bar z&s+3\end{pmatrix}.
$$
它的行列式为 $(s+2)(s+3)-s=s^2+4s+6$。另一方面 (70.5) 给出 $2![3+2s+s^2/2]$，两者相等。非对角元的乘积必须是 $s$，而不是 $z^2$ 或 $\bar z^2$。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

由 (70.5)，$D_3=6[4+3s+s^2+s^3/6]=24+18s+6s^2+s^3$。条件均值为
$$
\frac{4+3+2/2!+1/3!}{1+1+1/2!+1/3!}=\frac{49/6}{16/6}=\frac{49}{16}.
$$
也可先取 $D_3(1)=49$，再除以 $3!$ 及未加权的有限指数和。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

$n=2$ 时 (70.6) 的比值是 $(2+s)/(1+s)=1+1/(1+s)$。当 $s=0$ 得二，与第六十九章中心均值公式相符；当 $s\to\infty$ 得一，是任意简单特征值重叠的最小可能值。但后一个结论仅是条件均值极限，并非把任何给定矩阵的左右特征向量变成相同的向量。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

使用标签对称性，$n\mathbb E[O_1|z_1|^2]=\int_{\mathbb C}|z|^2\mathcal O_n(z)d^2z$。极坐标积分使第 $k$ 项多出因子 $(k+1)!/k!=k+1$。故
$$
\mathbb E[O_1|z_1|^2]=n^{-1}\sum_{k=0}^{n-1}(n-k)(k+1)
=\frac{(n+1)(n+2)}6.
$$
最后对 $j=k+1$ 展开为 $(n+1)\sum_{j=1}^n j-\sum_{j=1}^nj^2$ 并除以 $n$。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

令 $Z(s)=\sum_{k=0}^{n-1}s^k/k!$、$p_k(s)=s^k/(k!Z(s))$。逐项求导给 $p_k'=(k/s-Z'/Z)p_k=(k-\mathbb E Q_s)p_k/s$，因为 $sZ'/Z=\mathbb E Q_s$。因此
$$
\frac{d}{ds}\mathbb E Q_s=\sum_k k p_k'
=\frac{\mathbb E Q_s^2-(\mathbb E Q_s)^2}{s}.
$$
若 $n>1$ 且 $s>0$，至少 $p_0,p_1$ 正，方差严格为正。由条件均值为 $n-\mathbb E Q_s$ 知其严格下降；连续性还延伸到 $s=0$ 的端点。

</div>

## 第七十一章

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

设 $r=|w|^2<1$，则
$$
\Pr(P_n\ge n)\le\Pr(|P_n/n-r|\ge1-r)
\le\frac{r}{n(1-r)^2}.
$$
依命题 71.1 的计算，当 $r/[n(1-r)^2]<1$ 时，绝对误差最多为 $\sqrt{r/n}/[1-r/(n(1-r)^2)]$，由 Cauchy–Schwarz 得分子界。固定 $r<1$ 时该量趋于零。$r=0$ 时误差本来就是零。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

设 $p_j=\Pr(P_n=j)$。于是
$$
\sum_{j=0}^{n-1}(n-j)p_j=n\sum_{j=0}^{n-1}p_j-n\sum_{j=1}^{n-1}p_{j-1}
=np_{n-1}=np_n.
$$
Stirling 公式给 $p_n=e^{-n}n^n/n!\sim(2\pi n)^{-1/2}$，中心极限及连续门槛给 $\Pr(P_n\le n-1)\to1/2$。于是 (71.1) 除以 $\sqrt n$ 趋于 $2/\sqrt{2\pi}=\sqrt{2/\pi}$。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

此时 $r=2$，故 $\Pr(L=j)=2^{-j-1}$，其概率生成函数为 $g(v)=1/(2-v)$ 对 $0\le v<2$。在 $v=1$ 求一、二阶导，得 $\mathbb E L=1$、$\mathbb E[L(L-1)]=2$，故方差 $2+1-1=2$。而 $m_n(w)\to1+\mathbb E L=2$。辅助缺口方差并不等于实际重叠的条件方差；定理 71.3 只通过缺口计算条件均值。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

有 $a_{n,0}=1$ 且 $0\le a_{n,j}\le r^{-j}$。依缺口归一化权重，
$$
m_n(w)=\frac{\sum_{j\ge0}(j+1)a_{n,j}}{\sum_{j\ge0}a_{n,j}}
\le\sum_{j\ge0}(j+1)r^{-j}=(1-r^{-1})^{-2}.
$$
同时它是 $j+1\ge1$ 的概率平均，故下界一。这里只用概率比消去了极小的整体截断概率，因而不需要对它本身作下界估计。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

当 $t\to-\infty$，$\Phi(-2t)\to1$ 而 $\varphi(2t)\to0$，故
$$
b(t)/(-2t)=1+\frac{\varphi(2t)}{-2t\Phi(-2t)}\longrightarrow1.
$$
对任意有限实数 $t$，分母 $\Phi(-2t)>0$，分子 $\int_{-\infty}^{-2t}(-2t-x)\varphi(x)dx$ 在严格正测度区间上为正，所以 $b(t)>0$。这是一个边缘过渡函数的性质，不等于对全部 $t$ 的有限阶误差均匀控制。

</div>

## 第七十二章

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

此时 $L=N-1$，(72.1) 的平面密度正比于 $(1-|u|^2)^{N-2}$ 于 $|u|<1$。极坐标积分的总质量为 $\pi\int_0^1(1-x)^{N-2}dx=\pi/(N-1)$，所以平面归一化常数为 $(N-1)/\pi$。平方模的密度为 $(N-1)(1-x)^{N-2}$ 于 $0<x<1$，其均值由 Beta 积分得 $1/N$。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

严格收缩条件要求 $1-|a|^2>0$。对 $I-T^*T$ 取 Schur 补，第二个条件为 $1-|c|^2-|b|^2/(1-|a|^2)>0$。故 $|a|,|c|<1$ 时允许的 $b$ 为半径 $\sqrt{(1-|a|^2)(1-|c|^2)}$ 的复平面圆盘，面积为 $\pi(1-|a|^2)(1-|c|^2)$；否则没有可行区域。密度为常数，积分上三角条目后每个谱点正好贡献一份指数一的权。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

$h_0=\pi\int_0^1(1-x)dx=\pi/2$，$h_1=\pi\int_0^1 x(1-x)dx=\pi/6$。因此带标签联合密度的归一化分母是 $2!\,h_0h_1=\pi^2/6$。这里不能遗漏 $2!$，因为积分是在全部带标签位置而非某一个标签次序对应的区域进行。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

将前 $n$ 个酉列按上下块写成 $(X^{\mathsf T},Y^{\mathsf T})^{\mathsf T}$，有 $I-X^*X=Y^*Y$，其中 $Y$ 为 $L\times n$。右端的秩至多 $L$，所以至少有 $n-L$ 个零特征值，$X^*X$ 对应至少 $n-L$ 个特征值一，也就是奇异值一。这样的 $X$ 落在矩阵球边界上（事实上落在零多项式 $\det(I-X^*X)=0$ 的集合中），而不属于 (72.1) 的严格收缩区域。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

写 $S=W\operatorname{diag}(s_1,\ldots,s_n)W^*$，$s_i>0$。单行右乘 $W,W^*$ 保持复行的实 Euclidean 体积，中间对第 $j$ 个复坐标的实部、虚部各乘 $\sqrt{s_j}$，故单行 Jacobian 为 $\prod_j s_j=\det S$。各行的坐标变换独立，得 $\det(S)^n$。若将 $(X,S)$ 联合变换到 $(C,S)$，第二组坐标保持原样，整体导数为块三角，上右块对 $S$ 的偏导不会改变对角两个块的行列式乘积。

</div>

## 第七十三章

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

$Y_1$ 密度 $2(1-x)$，累计函数 $2a-a^2$；$Y_2$ 密度 $6x(1-x)$，累计函数 $3a^2-2a^3$。独立表示给
$$
\Pr(\mathcal R^2\le a)=(2a-a^2)(3a^2-2a^3)=6a^3-7a^4+2a^5.
$$
端点 $a=0,1$ 分别给零和一，与没有边界原子的事实一致。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

由无序半径分解，
$$
\mathbb E\sum_i |z_i|^2=\sum_{k=1}^n\frac{k}{k+L}=n-L\sum_{j=L+1}^{L+n}\frac1j.
$$
按 $n$ 归一化，在 $L/n\to\lambda$ 时 Riemann 和给出 $\int_0^1 t/(t+\lambda)dt=1-\lambda\log((1+\lambda)/\lambda)$。这里是平方模的均值，不是平均半径的平方。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

令 $\lambda=(1-c)/c$，面积极坐标积分给
$$
\int p_c(z)d^2z=\lambda\int_0^c(1-x)^{-2}dx
=\lambda\,\frac{c}{1-c}=1.
$$
$c=1/3$ 时 $\lambda=2$，令半径平方 $x$ 满足 $2x/(1-x)=1/2$，解得 $x=1/5$，在 $0<c$ 内，所以半质量半径为 $1/\sqrt5$。

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

由练习 73.1，在 $a=1/2$ 时 $p_1=3/4$、$p_2=1/2$。计数为两个独立 Bernoulli 之和，得到零点概率 $(1-p_1)(1-p_2)=1/8$，两点概率 $p_1p_2=3/8$，恰一点概率 $1/2$。方差为 $p_1(1-p_1)+p_2(1-p_2)=3/16+1/4=7/16$。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

定理 73.4 的指数估计说明对固定 $a>c$ 且 $a<1$，存在常数 $\eta>0$、$n_0$，使 $n\ge n_0$ 时 $\Pr(\mathcal R^2>a)\le n e^{-\eta(N-1)}$。由于 $N\ge2n$，该级数可求和。第一 Borel–Cantelli 引理不要求不同阶矩阵独立，即知该事件只发生有限次。对可数递减序列 $a\downarrow c$ 作交集，且 $\mathcal R\le1$，得到 $\limsup_n\mathcal R\le\sqrt c$ 几乎必然；此处并未由上尾估计独自证明下极限。

</div>

## 第七十四章

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

依 (74.2) 的主块映射，矩阵为
$$
\begin{pmatrix}-\tau_{1,i}&\tau_{1,j}\\\tau_{2,j}&-\tau_{2,i}\end{pmatrix}.
$$
它的复行列式为 $\tau_{1,i}\tau_{2,i}-\tau_{1,j}\tau_{2,j}=\lambda_i-\lambda_j$，实 Jacobian 为 $|\lambda_i-\lambda_j|^2$。符号与 $d=2$ 的总公式 $(-1)^{d-1}(\lambda_j-\lambda_i)$ 相符。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

主块为
$$
\begin{pmatrix}
-\tau_{1,i}&\tau_{1,j}&0\\
0&-\tau_{2,i}&\tau_{2,j}\\
\tau_{3,j}&0&-\tau_{3,i}
\end{pmatrix}.
$$
若第一行取第一列，第三行只可取第三列，第二行也只能取第二列；若第一行取第二列，则第二行取第三列、第三行取第一列。故只剩主对角与循环 $(1,2,3)\mapsto(2,3,1)$ 两项，后者排列符号为正，结果为 $-\lambda_i+\lambda_j$，符合 $d=3$ 总公式。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

模平方为 $E_1E_2$，两个独立指数变量各有均值一和二阶矩二。乘积的均值为一，二阶矩为四，所以方差三。公式 (74.3) 在 $d=2,k=1,2$ 时依次为 $(1!)^2=1$、$(2!)^2=4$，与这两个直接矩相符。

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

对基准独立的 $z_1,z_2\sim\nu_d$，旋转不变性给 $\int z\,d\nu_d(z)=0$（一阶模矩有限），故展开
$$
|z_1-z_2|^2=|z_1|^2+|z_2|^2-z_1\bar z_2-\bar z_1z_2
$$
后，混合项由独立性积分为零，各平方模积分均为 $(1!)^d=1$，总质量二。因此 $2!\,(0!)^d(1!)^d=2$ 确是归一化分母。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

将两个核展开成有限双重和，在 $u$ 上利用 $\int\bar u^k u^\ell d\nu_d(u)=\delta_{k\ell}(k!)^d$，即可消掉 $\ell$ 并恢复 $K_{n,d}(z,v)$。对角上逐项积分同一等式给 $\sum_{k=0}^{n-1}1=n$。核基准概率测度 $\nu_d$ 已经包含标准复高斯标量乘积的径向权重，所以不应再次乘高斯面积密度。

</div>

## 第七十五章

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

无序表示是 $G_{1,1}G_{2,1}$ 与 $G_{1,2}G_{2,2}$。前者均值一、二阶矩四、方差三；后者每个因子均值二、二阶矩六，故乘积均值四、二阶矩三十六、方差二十。它们使用不同的独立 Gamma 变量，故平方模之和均值五、方差二十三。带标签谱点的平方模经均匀排列后未必独立；只因为求和不依赖排列，才可在独立代表示中计算。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

$d=3$ 的累计半径质量为 $r^{2/3}$。取 $r=1/8$ 得 $(1/8)^{2/3}=1/4$。令 $r^{2/3}=1/2$，解得 $r=2^{-3/2}$。平方模的极限可用 $T^3$ 表示，$T$ 在 $[0,1]$ 均匀，故平均平方模为 $\int_0^1t^3dt=1/4$。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

归一化后，(75.2) 除以 $n^{dq+1}$ 等于
$$
\frac1n\sum_{k=1}^n\left(\prod_{j=0}^{q-1}\frac{k+j}{n}\right)^d.
$$
固定 $q,d$ 时第一次括号内的乘积与 $(k/n)^q$ 之差一致趋零：逐因子相减，各因子有统一上界，而 $(k+j)/n-k/n=j/n$ 一致趋零。故 Riemann 和极限为 $\int_0^1t^{dq}dt=1/(dq+1)$。极限密度的平方模表示 $T^d$ 给出同一结果。这里期望收敛由显式矩公式证明，而不是仅靠弱收敛。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

令 $\delta=1-(1-\varepsilon)^{1/d}>0$。如果所有 $G_{a,n}/n\ge1-\delta$，则 $R_{n,n}\ge(1-\delta)^d=1-\varepsilon$。最大平方模在分布上至少为该变量，所以
$$
\Pr(\max_j|\xi_j|^2<1-\varepsilon)\le\sum_{a=1}^d\Pr(G_{a,n}/n<1-\delta)\le \frac{d}{n\delta^2}.
$$
亦可和一取最小值以得到任何 $n$ 时的不超过一的上界。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

极坐标给
$$
\int|z|^q p_d(z)d^2z=\frac2d\int_0^1r^{q+2/d-1}dr
=\frac{2}{2+dq}.
$$
有限阶谱不必严格落在单位圆盘，因此 $q>0$ 时 $|z|^q$ 在全平面无界；弱收敛仅控制有界连续函数的积分。极少数很大模的点可以贡献不可忽视的经验高次矩，故需要额外尾控制（如练习 75.3 的显式矩公式），才可推出那些期望收敛。

</div>

## 第七十六章

<div data-mb-solution="ch76-ex01-answer" data-mb-for="ch76-ex01">

递推给 $\psi(2)=\psi(1)+1$，$\psi(3)=\psi(1)+3/2$，故增长指数分别为 $\psi(1)/2+1/2$、$\psi(1)/2+3/4$。同理 $\psi_1(2)=\psi_1(1)-1$，$\psi_1(3)=\psi_1(1)-5/4$，中心极限方差分别为 $(\psi_1(1)-1)/4$ 与 $(\psi_1(1)-5/4)/4$。它们均为正，因为对应对数 Gamma 变量非退化。

</div>

<div data-mb-solution="ch76-ex02-answer" data-mb-for="ch76-ex02">

两端对数分别除以 $d$ 后同时收敛到 $\psi(3)/2$、$\psi(1)/2$，所以差的极限为
$$
\frac{\psi(3)-\psi(1)}2=\frac12(1+1/2)=3/4.
$$
因此 $\log(\mathcal R_{3,d}/\mathcal R_{1,d})=3d/4+o(d)$ 几乎必然。指数为正，且对任意 $\varepsilon>0$，充分大的 $d$ 上该比值介于 $e^{(3/4-\varepsilon)d}$ 与 $e^{(3/4+\varepsilon)d}$ 之间。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

行列式模是所有特征值模的乘积，不依赖它们的排序。取对数后为 $\sum_{k=1}^n\log\mathcal R_{k,d}$。定理 76.3 给联合独立高斯极限，通过连续线性映射求和，得
$$
\frac{\log|\det P_d|-\frac d2\sum_{k=1}^n\psi(k)}{\sqrt d}
\Rightarrow N\left(0,\frac14\sum_{k=1}^n\psi_1(k)\right).
$$
方差相加来自极限正态变量的独立性，而非实际有限阶的标签特征值必然独立。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

两个指数依次为 $\psi(1)/2-\log2/2$ 与 $(\psi(1)+1)/2-\log2/2$，方差依次为 $\psi_1(1)/4$ 与 $(\psi_1(1)-1)/4$。归一化只减去每一步乘积共同的确定对数尺度，因此相邻指数差仍为 $1/2$，相应中心化之后的波动方差也不变。

</div>

<div data-mb-solution="ch76-ex05-answer" data-mb-for="ch76-ex05">

独立和给 $\operatorname{Var}(X_{k,d})=\psi_1(k)/(4d)$，Chebyshev 不等式给
$$
\Pr(|X_{k,d}-\psi(k)/2|>\delta)\le \frac{\psi_1(k)}{4d\delta^2}.
$$
该上界对固定 $k,\delta$ 趋零，足以给依概率收敛。但其右端关于 $d$ 的调和级数发散，所以不能仅由这个概率界应用第一 Borel–Cantelli；定理 76.2 使用了可求和的指数尾界补足此点。

</div>

## 第七十七章

<div data-mb-solution="ch77-ex01-answer" data-mb-for="ch77-ex01">

$r=1$ 时 $V_d(Q_0)=\|P_dQ_0\|$，每步新增体积平方为 Gamma$(n,1)$。因此对数范数除以 $d$ 几乎必然趋于 $\psi(n)/2$，减去 $d\psi(n)/2$ 再除以 $\sqrt d$ 的极限是中心正态，方差 $\psi_1(n)/4$。定理 77.4 给最大奇异值也具有指数 $\psi(n)/2$，但固定向量的中心极限并没有自动证明最大奇异值的同一中心极限。

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

新增体积平方为形状 $3,4$ 的两个独立 Gamma 之积，故指数为 $S_2=(\psi(3)+\psi(4))/2$，中心极限方差为 $(\psi_1(3)+\psi_1(4))/4$。坐标二子空间有 $\binom42=6$ 个，外幂范数上界常数 $\sqrt6$。第二大奇异值指数是 $S_2-S_1=\psi(3)/2$，因为 $S_1=\psi(4)/2$。

</div>

<div data-mb-solution="ch77-ex03-answer" data-mb-for="ch77-ex03">

此时 $E_J$ 是整个空间的一个酉基，$V_d^2=\det(P_d^*P_d)=|\det P_d|^2$，故 $V_d=|\det P_d|$。式 (77.3) 中的中心为 $d(\psi(1)+\psi(2)+\psi(3))/2$，方差和为 $(\psi_1(1)+\psi_1(2)+\psi_1(3))/4$，正与练习 76.3 一致。这里没有子空间方向的最大值，因为最高外幂是一维。

</div>

<div data-mb-solution="ch77-ex04-answer" data-mb-for="ch77-ex04">

$n=2$ 时 (77.6) 给 $\frac12(\psi(2)-\psi(1))=1/2$。若各因子乘非零标量 $b$，新的乘积为 $b^dP_d$，每个奇异值精确乘 $|b|^d$。因此奇异值对数除以 $d$ 恰增加 $\log|b|$，最大与最小奇异值的比值不改变，条件数在每个有限长度也完全不变。

</div>

<div data-mb-solution="ch77-ex05-answer" data-mb-for="ch77-ex05">

取 $P_M=\left(\begin{smallmatrix}1&M\\0&-1\end{smallmatrix}\right)$，$M>0$。三角阵谱为 $1,-1$，均具有模一；但 $\|P_M e_2\|=\sqrt{M^2+1}$，故 $s_1\ge\sqrt{M^2+1}$。又 $s_1s_2=|\det P_M|=1$，所以条件数 $s_1/s_2=s_1^2\ge M^2+1$，可任意大。此二谱简单的例子表明有限阶非正规矩阵的谱模并不决定奇异值；定理 77.4 的一致性是特定随机乘积的长期对数极限结论。

</div>

## 第七十八章

<div data-mb-solution="ch78-ex01-answer" data-mb-for="ch78-ex01">

$B$ 的密度为 $(\pi\sigma^2)^{-1}e^{-|z-m|^2/\sigma^2}$，在整个平面不超过 $1/(\pi\sigma^2)$。对 $|z|\le t$ 积分，得上界 $t^2/\sigma^2$。当 $m=0$，$|Z|^2$ 为率一指数，故原概率精确为 $1-e^{-t^2/\sigma^2}$，与上界在小 $t$ 时同阶。

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

均值为零时，引理 78.1 的首行条件投影 $D/\sigma$ 是标准复高斯，故 $\|B^{-1}x\|^p$ 与 $\sigma^{-p}E^{-p/2}$ 同分布。率一指数积分给
$$
\mathbb E\|B^{-1}x\|^p=\sigma^{-p}\int_0^\infty v^{-p/2}e^{-v}dv.
$$
积分在零处可积当且仅当 $p<2$，此时恰为 $\sigma^{-p}\Gamma(1-p/2)$；$p\ge2$ 时零端积分发散。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

$n>1$ 时设 $E$ 为第一复高斯坐标的模平方、$S$ 为其余坐标的模平方和。前者为率一指数，后者为独立 Gamma$(n-1,1)$。事件 $E/(E+S)\ge a$ 等价于 $E\ge aS/(1-a)$。条件于 $S$，概率为 $e^{-aS/(1-a)}$，再使用 Gamma Laplace 变换得到 $(1+a/(1-a))^{-(n-1)}=(1-a)^{n-1}$。$n=1$ 时单位向量唯一坐标模平方为一，故对 $0<a<1$ 上尾为一。

</div>

<div data-mb-solution="ch78-ex04-answer" data-mb-for="ch78-ex04">

由 (78.3) 及 $\sigma^{-2}=n$，任意 $C>0$ 有 $\Pr(\|B^{-1}\|_{\mathrm{op}}\ge C)\le4n^2/C^2$。取 $C(n,\eta)=2n/\sqrt\eta$，则后者不超过 $\eta$。因此以至少 $1-\eta$ 的概率逆算子范数不超过这个值，且此界不依赖确定均值矩阵的范数。

</div>

<div data-mb-solution="ch78-ex05-answer" data-mb-for="ch78-ex05">

$GG^*$ 的最小特征值为 $s_{\min}(G)^2$。定理 25.3 给它的生存函数 $e^{-nu}$ 于 $u\ge0$，因此
$$
\Pr(s_{\min}(\sigma G)\le t)=\Pr(s_{\min}(G)^2\le t^2/\sigma^2)=1-e^{-nt^2/\sigma^2}.
$$
记 $a=nt^2/\sigma^2$，当 $a\to0$，精确概率与 $a$ 的比趋于一；定理 78.2 的统一上界为 $4a$（此时小于一）。故其阶数正确，但常数四不等于中心情形的最优小球系数一。

</div>

## 第七十九章

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

单行矩阵的唯一奇异值是行的欧氏范数，故 $s_1^2=\sigma^2\sum_{j=1}^n|G_{1j}|^2$ 与 $\sigma^2$ 乘 Gamma$(n,1)$ 同分布。其倒数期望为 $\sigma^{-2}\Gamma(n-1)/\Gamma(n)=1/[\sigma^2(n-1)]$，这里 $n>1$ 保证积分存在，也恰等于引理 79.2 中 $m=1$ 的上界。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

删除两行后矩形阵有八行，余维参数 $n-m=2$。若第五小奇异值不超过 $t$，则矩形阵至少三个奇异值不超过 $t$。Markov 界为
$$
\Pr(s_{(5)}\le t)\le\min(1,(8/2)t^2/(3\sigma^2))
=\min(1,4t^2/(3\sigma^2)).
$$
统一表达为 $\min(1,60t^2/(25\sigma^2))=\min(1,12t^2/(5\sigma^2))$，因简化常数而略弱。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

令 $N_n(t)=n\mu_n([0,t])$。依 (79.4)，$\mathbb E N_n(1/n)\le n(3\sqrt6/n)=3\sqrt6$（亦可与 $n$ 比较）。对 $K>0$，Markov 不等式给 $\Pr(N_n(1/n)>K)\le\min(1,3\sqrt6/K)$。它控制的是小奇异值的数量，不是宣称每次抽样都会出现固定数量。

</div>

<div data-mb-solution="ch79-ex04-answer" data-mb-for="ch79-ex04">

对 $0<s\le\varepsilon$ 有 $s^{-p}=\varepsilon^{-p}+\int_s^\varepsilon p t^{-p-1}dt$。因此用 Tonelli 及 (79.4)，
$$
\begin{aligned}
\mathbb E\int_{(0,\varepsilon]}s^{-p}d\mu_n(s)
&=\varepsilon^{-p}F_n(\varepsilon)+\int_0^\varepsilon pt^{-p-1}F_n(t)dt\\
&\le 3\sqrt6\left(\varepsilon^{1-p}+p\int_0^\varepsilon t^{-p}dt\right)
=\frac{3\sqrt6}{1-p}\varepsilon^{1-p}.
\end{aligned}
$$
$p\ge1$ 时所得最后积分发散，因而此计数界本身不保证该阶负矩存在或统一可控。

</div>

<div data-mb-solution="ch79-ex05-answer" data-mb-for="ch79-ex05">

取 $\nu_n=(1-1/n)\delta_1+(1/n)\delta_{e^{-n}}$。对任意有界连续函数，其积分与在一点一上的取值之差至多 $2\|f\|_\infty/n$，故弱收敛到 $\delta_1$。但 $\int\log s\,d\nu_n=(1/n)(-n)=-1$ 恒定，而极限测度对数积分为零。该序列的零端质量在 $t=e^{-n}$ 时为 $1/n$，不能满足 (79.4) 的统一线性期待计数界。因此不具备命题 79.6 中由复高斯扰动保证的零端可积性条件。

</div>

## 第八十章

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

$\det(A-zI)=z^2$，所以 $U_A(z)=\log|z|$ 对 $z\ne0$ 成立，在零点为负无穷。引理 80.1 给
$$
(2\pi)^{-1}\int_{\mathbb C}\log|z|\,\Delta\varphi(z)d^2z=\varphi(0).
$$
因两个特征值均为零，以代数重数计的经验谱恰为 $(\delta_0+\delta_0)/2=\delta_0$，故测试函数积分如上。

</div>

<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

块矩阵为 $\left(\begin{smallmatrix}0&a-z\\\overline{a-z}&0\end{smallmatrix}\right)$，特征值为 $\pm|a-z|$（若 $a=z$ 则两个零）。令 $s=|a-z|$。正则化势为 $\frac12\log(s^2+\eta^2)$，而变换为 $m(i\eta)=i\eta/(s^2+\eta^2)$。求导得 $\eta/(s^2+\eta^2)$，恰等于该变换的虚部，亦适用于 $s=0$、$\eta>0$。

</div>

<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

依定义
$$
U_{A,\eta}(z)-\log\eta=\frac1{2n}\sum_j\log(1+s_j^2/\eta^2).
$$
对任意 $u\ge0$ 有 $0\le\log(1+u)\le u$，因此右侧最多为 $\frac1{2n\eta^2}\sum_j s_j^2=\|A-zI\|_F^2/(2n\eta^2)$，且非负。固定 $A,z$ 时，随 $\eta\to\infty$ 上界趋于零，正是积分公式所用边界值。

</div>

<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

所有奇异值 $s_j\ge a>0$，故
$$
U_{A,\eta}(z)-U_A(z)=\frac1{2n}\sum_j\log(1+\eta^2/s_j^2)
\le\frac{\eta^2}{2a^2}.
$$
差值显然非负。对一列矩阵，若最小移位奇异值 $a$ 随尺寸趋于零，上界对固定 $\eta$ 未必趋于零，甚至可能发散。因此控制平面谱的大矩阵极限需要统一的零端对数尾估计，而非直接交换极限。

</div>

<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

对 Hermitian $A$，取酉对角化 $A=W\operatorname{diag}(\lambda_j)W^*$，故 $(A-zI)^*(A-zI)$ 酉相似于对角元 $|\lambda_j-z|^2=(\lambda_j-x)^2+y^2$ 的正阵。因 $y\ne0$，全部奇异值严格正。对数势为 $\frac1{2n}\sum_j\log((\lambda_j-x)^2+y^2)$，等于对实轴经验谱逐点积分函数 $\log|z-\lambda|$，因此与实轴上的谱定义一致。

</div>

## 第八十一章

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

$S_n^*S_n=\operatorname{diag}(1,\ldots,1,0)$，所以它的奇异值为 $n-1$ 个一及一个零；$T_n$ 酉，奇异值全为一。两者在 $0\le t<1$ 的不超过 $t$ 计数差恰为一，在 $t\ge1$ 时差为零，满足 (81.1)。另一方面，$S_n$ 幂零故全部特征值为零，而 $T_n$ 为循环移位，其谱为 $e^{2\pi i j/n}$（$0\le j<n$），极限为单位圆周均匀测度。

</div>

<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

取 $r=2$、$R/\varepsilon=n^2$，(81.2) 的上界为 $(2/n)\log(n^2)=4\log n/n$，趋于零。这是截断阈值本身随尺寸变动时仍有效的确定性秩界；它没有给出阈值以下的未截断对数积分，所以单靠此界还不能证明平面谱稳定。

</div>

<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

此时 $\log(R/\varepsilon)=\log n$，$|\log\varepsilon|=(\log n)/2$。依 (81.4)，对 $n\ge2$ 的任意固定圆盘有
$$
\sup_{|z|\le K}\mathbb E|U_{A_n}(z)-U_{B_n}(z)|
\le \frac{r_0\log n}{n}
+\frac{6\sqrt6}{\sqrt n}(1+\tfrac12\log n)+\frac{2C_K}{\sqrt n}.
$$
三项都趋于零；后两项对秩的取值不敏感，来自小奇异值对数尾与大奇异值二阶矩。

</div>

<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

用 $A=UTU^*$，其中 $T$ 上三角，对角元为 $\lambda_j$。Frobenius 范数酉不变，故 $\|A\|_F^2=\sum_j|\lambda_j|^2+\sum_{i<j}|T_{ij}|^2\ge\sum_j|\lambda_j|^2$。对半径 $K>0$，每个落在外部的特征值模平方超过 $K^2$，于是
$$
\nu_A(\{|z|>K\})\le \frac{\|A\|_F^2}{nK^2}.
$$
若归一化 Frobenius 范数平方的期望有统一上界，便得到平面谱期望尾部的一致控制。

</div>

<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

令 $N_n=0$，取同一 $G_n$ 耦合 $A_n=M_n+G_n/\sqrt n$ 与 $B_n=G_n/\sqrt n$。秩差为 $r_n=o(n)$，Frobenius 矩条件由已知假设满足，所以定理 81.2 给每个有界连续实测试函数的经验积分差在 $L^1$、从而依概率趋于零。第二十章已证明 $B_n$ 的经验测度依概率弱收敛至均匀单位圆盘，故 $A_n$ 的测试函数积分同样依概率趋向该圆盘积分。再用练习 81.4 的期望尾控制与圆盘内可数稠密连续测试函数族，得弱拓扑中的依概率收敛。

</div>

## 第八十二章

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

在 Hermitization 的前 $n$ 个坐标和后 $n$ 个坐标中，$V$ 仅作用于第 $i$ 个前部坐标和第 $j$ 个后部坐标。在这两个坐标的子空间内矩阵为 $\left(\begin{smallmatrix}0&a\\\bar a&0\end{smallmatrix}\right)$，其特征值是 $|a|,-|a|$。其余坐标作用为零，故秩二、算子范数 $|a|$。这与迹上界中出现的 $2|a|^k$ 完全一致。

</div>

<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

四个取值对称，故实部、虚部均值均零；它们各自平方均值都是 $1/2$，而每个可能取值的实虚乘积都为零，所以协方差为零。这与标准复高斯二维矩相同。所有取值的模均为一，因此 $\mathbb E|x|^3=1$。

</div>

<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

替换期待差为 $O(n^{-1/2}n^{3/10})=O(n^{-1/5})$。方差为 $O(n^{-1}n^{2/10})=O(n^{-4/5})$，其平方根即标准差为 $O(n^{-2/5})$。三项均趋于零，且此处只针对正则化势，不自动估计去正则化的偏差。

</div>

<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

实对称符号变量的实部均值零、方差一，虚部恒为零，所以实二维协方差矩阵为 $\operatorname{diag}(1,0)$；标准复高斯则是 $\operatorname{diag}(1/2,1/2)$。虽然两者复方差 $\mathbb E|x|^2$ 都为一，但二次 Taylor 项并不一定相消。也可由 $\mathbb E x^2=1$ 与标准复高斯的零值之差辨认出不匹配。

</div>

<div data-mb-solution="ch82-ex05-answer" data-mb-for="ch82-ex05">

令 $C'=C+uE_{ij}$，沿实参数线段 $t\in[0,1]$，引理 82.1 给 $|F'(t)|\le |u|/(n\eta)$，积分即得同样的差界。其推导依赖 Hermitian 预解式范数始终 $\le1/\eta$；若取消正则化参数，移位矩阵可能在连接两条目的路径上奇异，使真正的对数行列式趋于负无穷，不能获得此种一致的全局 Lipschitz 常数。

</div>

## 第八十三章

<div data-mb-solution="ch83-ex01-answer" data-mb-for="ch83-ex01">

注意 $\eta^2/[t(t^2+\eta^2)]=1/t-t/(t^2+\eta^2)$，其原函数为 $\log t-\frac12\log(t^2+\eta^2)$，无穷远极限为零。故从 $s$ 积到无穷得到 $\frac12\log(1+\eta^2/s^2)$。代入期待计数上线性界，余下积分为
$$
(C/\alpha)\int_0^\infty \frac{\eta^2}{t^2+\eta^2}dt
=(C\eta/\alpha)\int_0^\infty\frac{du}{1+u^2}=\pi C\eta/(2\alpha).
$$

</div>

<div data-mb-solution="ch83-ex02-answer" data-mb-for="ch83-ex02">

例如取 $\gamma=1/8$，介于 $1/12$ 与 $1/6$ 之间。三项分别为 $O(n^{1/12-1/8})=O(n^{-1/24})$、$O(n^{-1/2+3/8})=O(n^{-1/8})$、$O(n^{-1/2+1/8})=O(n^{-3/8})$。最慢趋零的是第一项，故总体误差可由 $O(n^{-1/24})$ 控制。

</div>

<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

极限圆盘半径 $R=\sqrt{1+\alpha^2}$，面积为 $\pi(1+\alpha^2)$，所以面积密度为 $[\pi(1+\alpha^2)]^{-1}\mathbf1_{\{|z|<R\}}$。对 $0\le r\le R$，累计质量为 $r^2/(1+\alpha^2)$；$r\ge R$ 时为一。这与高斯比较模型的整体缩放完全对应。

</div>

<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

四个复值对称，期望零，模恒为一故二阶复方差一；平方分别为 $1,1,-1,-1$，均值零；第三绝对矩也恒为一。故满足 (83.3) 且一致第三绝对矩上界为一。平滑强度 $\alpha_n=n^{-1/20}$ 满足 $\beta=1/20<1/6$，并趋于零，因此定理 83.2 给出均匀单位圆盘概率测度的依概率弱极限。

</div>

<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

若 $\alpha_n=n^{-1/6}$，第一项的量级为 $n^{1/6-\gamma}$，要趋于零必须 $\gamma>1/6$。第二项量级为 $n^{-1/2+3\gamma}$，要趋于零必须 $\gamma<1/6$。同一个幂次不可能同时满足二者；在相等时两界也不能推出趋零。因此这个误差估计不能用该选择证明结论，而不是说 $\alpha_n=n^{-1/6}$ 的矩阵实际不满足圆律。

</div>

## 第八十四章

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

令 $a=\sqrt{(1+\tau)/2}$、$b=\sqrt{(1-\tau)/2}$。独立 GUE 的均值零且 $\mathbb E(H_\ell)_{ij}(H_\ell)_{ji}=1$，故
$$
\mathbb E(A_{ij}A_{ji})=a^2-b^2=\tau,\qquad
\mathbb E|A_{ij}|^2=a^2+b^2=1.
$$
交叉项均因两个 Hermitian 因子独立且中心化而消失。$\tau=0$ 时 (84.2) 简化为 $\exp(-\operatorname{tr}AA^*)$，归一化后正是独立标准复高斯全矩阵密度。

</div>

<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

生成函数中 $t^4$ 的系数为 $z^4/4!-\tau z^2/4+\tau^2/8$，故 $P_4=z^4-6\tau z^2+3\tau^2$。首一递推给 $P_4=zP_3-3\tau P_2=z(z^3-3\tau z)-3\tau(z^2-\tau)$，得到同式。由 (84.6)，平方范数为 $4!=24$，与 $\tau$ 无关。

</div>

<div data-mb-solution="ch84-ex03-answer" data-mb-for="ch84-ex03">

$n=1$ 时 Vandermonde 为空积，(84.7) 即为 $\gamma_\tau$。实虚坐标分别是均值零、方差 $(1+\tau)/2$、$(1-\tau)/2$ 的独立正态，因此 $\mathbb E z^2=\mathbb E x^2-\mathbb E y^2+2i\mathbb E xy=\tau$。$\tau>0$ 时实轴方向的方差较大，$\tau<0$ 时虚轴方向较大；两方向方差总和为一。

</div>

<div data-mb-solution="ch84-ex04-answer" data-mb-for="ch84-ex04">

两个独立 $\gamma_\tau$ 标量 $Z_1,Z_2$ 均值零、模平方期望一。故 $|Z_1-Z_2|^2$ 展开后的两个交叉项因独立中心化而期望零，剩余对角项的期望和为二。归一化分母 $2!\cdot0!\cdot1!=2$，与 (84.7) 一致。

</div>

<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

$P_0=1,P_1=z$，所以 $K_{2,\tau}(z,u)=1+z\bar u$。对角强度积分为 $\int(1+|z|^2)d\gamma_\tau(z)=1+1=2$。但它是相对于 $\gamma_\tau$ 的核对角强度，平面面积强度还须乘 (84.3) 的各向异性高斯密度，其中明确含有参数 $\tau$，故整个谱分布仍依赖参数。

</div>

## 第八十五章

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

式 (85.1) 在 $p=q=1$ 时是 $\frac1n\sum_{k<n}\|M_np_k\|^2$。正交性及 (85.2) 给单项 $(k+1+\tau^2 k)/n$，所以
$$
\mathbb E\int |w|^2d\nu_n(w)
=\frac{1+\tau^2}{2}+\frac{1-\tau^2}{2n}.
$$
极限为 $(1+\tau^2)/2$。均匀单位圆盘点模平方期望为 $1/2$，二次角矩为零，故 $\mathbb E|W+\tau\bar W|^2=(1+\tau^2)/2$，与之相同。

</div>

<div data-mb-solution="ch85-ex02-answer" data-mb-for="ch85-ex02">

连续两步回到指标 $k$，只可能先上升再下降（系数为 $\tau(k+1)/n$）或先下降再上升（系数为 $\tau k/n$；$k=0$ 时为零）。故 $\langle p_k,M_n^2p_k\rangle=\tau(2k+1)/n$。求和再除以 $n$ 得 $\tau\sum_{k=0}^{n-1}(2k+1)/n^2=\tau$，这是每个有限尺寸的精确结果。

</div>

<div data-mb-solution="ch85-ex03-answer" data-mb-for="ch85-ex03">

均匀圆盘中两个坐标各有方差 $1/4$（模平方均值 $1/2$ 且旋转对称），所以两个方向的二阶矩分别为 $(1+\tau)^2/4$、$(1-\tau)^2/4$。展开 $(W+\tau\bar W)^4$，除 $6\tau^2 W^2\bar W^2$ 外，每项在角度上含有非零频率，角积分为零。因为 $\mathbb E|W|^4=1/3$，故 $\mathbb E Z^4=2\tau^2$。

</div>

<div data-mb-solution="ch85-ex04-answer" data-mb-for="ch85-ex04">

半轴分别为 $1+\tau=3/2$ 与 $1-\tau=1/2$；椭圆面积为 $3\pi/4$，面积密度为 $4/(3\pi)$ 于内部。两条半轴各缩为一半后面积缩为原来四分之一，极限密度均匀，故内椭圆质量为 $1/4$。这不同于轴长度的简单平均，但与二维面积缩放完全一致。

</div>

<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

先由较高一阶偶矩的有界性统一控制某一固定偶矩在大圆盘外的尾积分，故弱极限的每个径向偶矩仍等于候选测度的对应矩。于是对任意 $\varepsilon>0$，
$$
\mu(|z|>R+\varepsilon)\le(R/(R+\varepsilon))^{2m},
$$
令 $m\to\infty$ 知该质量为零，取可数 $\varepsilon\downarrow0$ 得所述支撑；当 $R=0$ 同理。不考虑角度时，$\delta_1$ 与单位圆周均匀概率就拥有相同的所有径向偶矩，而二者角度分布显然不同。因此要确定平面谱，还需混合复矩或其他包含角度的信息。

</div>

## 第八十六章

<div data-mb-solution="ch86-ex01-answer" data-mb-for="ch86-ex01">

以 $\gamma=(1\,2\,3\,4)$，配对 $(1\,2)(3\,4)$ 使 $\gamma\pi$ 为 $(1\,3)(2)(4)$，有三循环；$(1\,4)(2\,3)$ 使其为 $(1)(2\,4)(3)$，同样三循环；交叉配对 $(1\,3)(2\,4)$ 给单个循环 $(1\,4\,3\,2)$，只有一循环。因此 $r=2$ 时 (86.2) 的三项分别为 $1,1,n^{-2}$，精确四阶迹期望为 $2+n^{-2}$。

</div>

<div data-mb-solution="ch86-ex02-answer" data-mb-for="ch86-ex02">

$XYXY$ 中两种颜色各出现两次，唯一同色配对为 $(1\,3)(2\,4)$，故按练习 86.1 的循环计数贡献 $n^{-2}$。而 $X^2Y^2$ 的唯一同色配对为 $(1\,2)(3\,4)$，贡献一。这两个精确值在大维数下趋于零和一，尽管词中两颜色的出现次数完全相同。

</div>

<div data-mb-solution="ch86-ex03-answer" data-mb-for="ch86-ex03">

同色 Wick 条件要求每种颜色的位置都能在本颜色内部两两配对。若某颜色出现奇数次，此要求无法满足，(86.2) 的求和集合为空，期待迹恰为零；若词的总长为奇数，也由高斯奇数矩为零。例如长度六的 $XXXYYY$ 中两种颜色各出现三次，所以期待归一化迹对任意 $n$ 都为零。

</div>

<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

位置一的伙伴必须为偶数位置，划分的两段都必须具有偶数个位置。令 $C_r$ 是 $2r$ 个同色位置的不交叉配对数，则选伙伴为 $2j$ 时得到 $C_{j-1}C_{r-j}$，相加给 $C_r=\sum_{j=1}^r C_{j-1}C_{r-j}$。由 $C_0=C_1=1$、$C_2=2$，得 $C_3=C_0C_2+C_1C_1+C_2C_0=5$。

</div>

<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

归一化迹为 $\frac1n\sum_iH_{ii}$。对角变量独立中心实正态，方差 $1/n$，故迹的均值零、方差 $n^{-2}\cdot n\cdot n^{-1}=n^{-2}$。对任何固定 $\varepsilon>0$，Chebyshev 偏离概率至多 $1/(n^2\varepsilon^2)$，关于 $n$ 可求和。第一 Borel–Cantelli 引理不要求这些事件独立，取可数误差阈值即可得到几乎必然收敛到零。

</div>

## 第八十七章

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

因为 $\varphi(x^2)=\varphi(y^2)=1$，两个括号均中心化且颜色不同，自由性给其乘积的迹状态为零。展开得到 $\varphi(x^2y^2)-\varphi(x^2)-\varphi(y^2)+1=0$，故 $\varphi(x^2y^2)=1$。这与词 $xxyy$ 唯一不交叉同色配对 $(1,2),(3,4)$ 的计数恰为一吻合。

</div>

<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

三个因子 $x,y^2-1,x$ 的迹状态均为零，相邻颜色不同，因此自由性给结果零。直接展开为 $\varphi(xyyx)-\varphi(x^2)$：前者唯一同色配对是外弦 $(1,4)$ 与内弦 $(2,3)$，彼此不交叉，所以为一；后者是同色一对也为一，二者相减得零。

</div>

<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

词中两个 $y$ 位置是该颜色的全部出现位置，所以在每个匹配颜色的配对中必须彼此相配，第二块必内部封闭。三个平方减一均为中心化项，相邻颜色交替，自由性给乘积的迹状态为零。也可以直接在定理 87.4 的容斥证明中观察：每个完整不交叉配对具有第二块这一可删的内部配对，删除或保留它的两项贡献符号相反而相消。

</div>

<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

二阶矩展开后交叉项同色配对不存在，故为 $a^2+b^2$。四阶同色词有两个不交叉配对，贡献 $2a^4+2b^4$；两次 $x$、两次 $y$ 的六种词中，$xyxy,yxyx$ 交叉贡献零，其余四种各有一个非交叉配对，贡献 $4a^2b^2$。含奇数颜色次数的项为零。总四阶矩为 $2(a^2+b^2)^2$，恰是方差 $a^2+b^2$ 的半圆律二阶与四阶矩。

</div>

<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

普通实变量可交换，$xyxy=x^2y^2$，独立性给 $\mathbb E x^2y^2=(\mathbb E x^2)(\mathbb E y^2)=1$。自由生成元虽为中心化、方差一，但四个交替颜色满足自由性的零矩条件，因此 $\varphi(xyxy)=0$；而 $\varphi(x^2y^2)=1$。这两个不同词的极限不同，正体现自由性保留了普通独立变量不具有的乘法次序结构。

</div>

## 第八十八章

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

不交叉配对 $(1,2),(3,4)$ 对应闭路 $a,b,a,c,a$（在根顶点访问两个不同叶）。配对 $(1,4),(2,3)$ 对应闭路 $a,b,c,b,a$（沿两条边进入再逐次退回）。两种闭路均有三个相异顶点、两条不同无向边且每条往返一次；这就是长度四的两个主阶相等模式。

</div>

<div data-mb-solution="ch88-ex02-answer" data-mb-for="ch88-ex02">

唯一匹配颜色的配对为 $(1,3),(2,4)$，它在圆周上交叉，因而由引理 88.1，不可能源于一条每边往返恰一次的主阶树闭路。定理 88.2 给期待绝对值至多 $O(n^{-1})$，极限为零。这是一般矩假设下的统一阶估计；对特定模型可以进一步计算更小的有限阶误差。

</div>

<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

可能非零的项中每条带色边至少出现两次，若总长度 $2r+1$ 为奇数，至多有 $r$ 条带色边，故顶点数至多 $r+1$。归一化因子 $n^{-1-(2r+1)/2}$ 乘至多 $n^{r+1}$ 个赋值，为 $n^{-1/2}$。长度三时顶点数至多二，归一化因子 $n^{-5/2}$，故至多 $n^{-1/2}$。一般条目的奇数矩虽未必零，归一化仍使此类贡献消失。

</div>

<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

展开为 $\mathbb E\operatorname{tr}_n W^2=n^{-2}\sum_{i,j}\mathbb E\xi_{ij}^2$。非对角输入二阶矩一，共 $n(n-1)$ 个位置（有序计数），故
$$
\mathbb E\operatorname{tr}_n W^2=1-1/n+\frac1{n^2}\sum_{i=1}^n\mathbb E\xi_{ii}^2.
$$
对角二阶矩有统一上界，最后一项为 $O(1/n)$，极限一。若对角方差并不全为一，有限 $n$ 的归一化值一般不会恰等于一。

</div>

<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

删除树中共享边后图断成两个分量，任何闭路每次跨到另一侧都最终需跨回，故对已使用该边的闭路，使用次数为至少二的偶数。两条闭路都使用它，总次数至少四。于是方差中可能共享边的主阶树（每边总出现两次）不能成立，定理 88.3 得 $O(n^{-2})$。Chebyshev 给偏离概率可求和，Borel–Cantelli 给单词几乎必然收敛；有限颜色的所有有限词可数，再取这些事件的交集，即得同时性。

</div>

## 第八十九章

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

背景 $\delta_a$ 时 $m=1/(a-z-m)$，整理为 $m^2+(z-a)m+1=0$。两根形式为 $\frac{-(z-a)\pm\sqrt{(z-a)^2-4}}{2}$，平方根选择在上半平面解析且无穷远渐近为 $z-a$ 的分支，取加号即得 $m\sim-1/(z-a)\sim-1/z$ 并具有正虚部；由定理 89.4 唯一性排除另一根。该根就是第二章标准半圆变换的平移版本，极限密度为 $\frac1{2\pi}\sqrt{4-(t-a)^2}\mathbf1_{\{|t-a|<2\}}$。

</div>

<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

两点对称背景给
$$
m=\tfrac12\left(\frac1{-a-z-m}+\frac1{a-z-m}\right)
=\frac{z+m}{a^2-(z+m)^2}.
$$
令 $z=i\eta$，由于背景关于零对称，如果 $m$ 是解，则 $-\bar m$ 同样满足方程且虚部正；上半平面唯一性给 $m=-\bar m$，故 $m=iv_\eta$、$v_\eta>0$。代入得 $v_\eta=(\eta+v_\eta)/[a^2+(\eta+v_\eta)^2]$，这是一维正根方程。

</div>

<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

由概率测度 $\nu$ 与 Cauchy–Schwarz，
$$
|m|^2=\left|\int(d-z-m)^{-1}d\nu\right|^2
\le \int |d-z-m|^{-2}d\nu.
$$
而取虚部的方程说明末项等于 $\operatorname{Im}m/(\eta+\operatorname{Im}m)$，严格小于一。取平方根即得该界。这种小于一的界来自特定自洽方程的反馈结构，当 $\eta$ 很小时比通用 $1/\eta$ 界强；并非对任意 Hermitian 预解式均成立。

</div>

<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

展开归一化迹得到 $n^{-1}\operatorname{Tr}D_n^2+2n^{-1}\operatorname{Tr}(D_nH_n)+n^{-1}\operatorname{Tr}H_n^2$。中项期待零（高斯中心化），末项期待恰为一，因为每个归一化矩阵条目模平方期望为 $1/n$。所以有限尺寸的期待二阶矩为 $n^{-1}\sum_i d_i^2+1$，若背景二阶矩趋于 $b$，其极限为 $b+1$。

</div>

<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

(89.1) 的平方根为 $\sqrt2\pi/(\sqrt n\,\eta)$。乘上 $|R_{ii}|\le1/\eta$，由 Cauchy–Schwarz 得对角方程协方差绝对值不超过 $\sqrt2\pi/(\sqrt n\,\eta^2)$。再除以模至少 $\eta$ 的分母 $d_i-z-\bar m_n$，对 $i$ 平均，不增常数，得 $\sqrt2\pi/(\sqrt n\,\eta^3)$。例如若 $\eta=n^{-1/4}$，该上界按 $n^{1/4}$ 增长，不能证明小尺度误差趋零；固定 $\eta>0$ 则明确趋于零。

</div>

## 第九十章

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

此时 $I(u,v)=1/(u^2+v^2)$。故 $|u|<1$ 时 $v=\sqrt{1-u^2}$，否则为零。正高度时 $m_\nu(u+iv)=-1/(u+iv)=-u+iv$，因此 $\chi(u)=2u$。真实谱正密度区间为 $|x|<2$，区间内 $\rho(x)=\pi^{-1}\sqrt{1-x^2/4}=(2\pi)^{-1}\sqrt{4-x^2}$，其他位置为零，确与标准半圆律一致。

</div>

<div data-mb-solution="ch90-ex02-answer" data-mb-for="ch90-ex02">

$I(u,v)=1/[(a-u)^2+v^2]$，故正高度区间为 $|u-a|<1$，在其中 $v=\sqrt{1-(u-a)^2}$，$m_\nu=a-u+iv$，从而 $\chi(u)=2u-a$。两辅助端点 $a\pm1$ 映射为实际端点 $a\pm2$；最大高度一在 $u=a$ 取得，真实坐标为 $a$，密度最高值 $1/\pi$。所以全部谱密度正是标准半圆律向右平移 $a$（若 $a<0$ 则向左）。

</div>

<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

若 $v>0$，$1=I(u,v)\le\sum_j p_j/v^2=1/v^2$，故 $v\le1$。若至少两个原子位置互异，则任意 $u$ 至少与一个位置不同，该原子权重严格正，故上式严格小于 $1/v^2$，即 $v<1$。零高度时同样有 $v\le1$。由 (90.6) 得 $\rho(x)\le1/\pi$，在多原子背景的正密度区域甚至逐点严格小于此值。

</div>

<div data-mb-solution="ch90-ex04-answer" data-mb-for="ch90-ex04">

将每个背景原子 $b_j$ 与其对称原子 $-b_j$ 对应，权重不变。由定义 $I(-u,v)=I(u,v)$，正高度唯一性及零规则给 $v(-u)=v(u)$。相同的换元给 $\operatorname{Re}m_\nu(-u+iv)=-\operatorname{Re}m_\nu(u+iv)$，所以 $\chi$ 奇。由 $\chi^{-1}$ 也为奇函数，$\rho(x)=v(\chi^{-1}(x))/\pi$ 是偶函数。

</div>

<div data-mb-solution="ch90-ex05-answer" data-mb-for="ch90-ex05">

记 $B=\max_j|b_j|$。当 $|u|>B+1$，有 $|u-b_j|\ge |u|-|b_j|>1$ 对每个 $j$ 成立，故 $I(u,0)<\sum_j p_j=1$，所以 $v(u)=0$。这仅限制辅助坐标；实际谱坐标由 $\chi(u)=u-m_\nu(u)$ 在零高度处给出，一般并非恒等映射。例如单原子零背景的辅助端点是 $\pm1$，真实谱端点却为 $\pm2$。

</div>

## 第九十一章

<div data-mb-solution="ch91-ex01-answer" data-mb-for="ch91-ex01">

$a=1$ 时 $q_\pm=3/2\pm3/2$，即 $q_+=3,q_-=0$，所以 $u_+=\sqrt3$。实际右端点为 $x_+=\sqrt3+\sqrt3/(3-1)=3\sqrt3/2$，左端点为其相反数。定理 91.1 的正密度区间是这两个端点之间除零之外的集合，其闭包含零；而 $v(0)=0$ 给 $\rho(0)=0$，故确为支撑内部的零密度临界点。

</div>

<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

$a=1/2<1$ 时 $\rho_a(0)=\sqrt{1-1/4}/\pi=\sqrt3/(2\pi)>0$。谱支撑是单个闭区间，内点都具有正密度。$a=2>1$ 时中心密度为零，而且定理 91.1 给出两段不相接的谱带，因为 $q_->0$ 导致实际内端点 $x_->0$；中间是开间隙而不是单点零密度。

</div>

<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

由 (91.1) 得 $(a^2-q)^2=a^2+q$，整理为 $q^2-(2a^2+1)q+a^4-a^2=0$。判别式为 $(2a^2+1)^2-4(a^4-a^2)=8a^2+1$，即得到 (91.2)。对于 $a>1$，两根乘积 $a^2(a^2-1)>0$，和 $2a^2+1>0$，故均正；二次多项式在 $q=a^2$ 的值为 $-2a^2<0$，所以 $a^2$ 严格位于两根之间。

</div>

<div data-mb-solution="ch91-ex04-answer" data-mb-for="ch91-ex04">

单原子零背景在 $u_0=1$ 处 $I(u_0,0)=1$，并且 $B_0=1/(0-1)^3=-1$，真实右端点为 $x_0=\chi(1)=2$。引理 91.3 给 $\rho(x)\sim\pi^{-1}\sqrt{2-x}$（从左趋近）。标准半圆律 $\rho(x)=\sqrt{(2-x)(2+x)}/(2\pi)$ 在 $x\uparrow2$ 时也恰有这一首项。

</div>

<div data-mb-solution="ch91-ex05-answer" data-mb-for="ch91-ex05">

由密度的偶对称及 (91.5)，
$$
\mu_1([-\varepsilon,\varepsilon])=2\int_0^\varepsilon\rho_1(x)dx
\sim\frac{\sqrt3}{\pi}\int_0^\varepsilon x^{1/3}dx
=\frac{3\sqrt3}{4\pi}\varepsilon^{4/3}.
$$
渐近关系可由密度首项的上下乘法误差夹住积分严格转移。对于 $a<1$ 且中心密度严格正的情形，其密度连续，区间质量反而为 $2\rho_a(0)\varepsilon+o(\varepsilon)$；尖点处的 $4/3$ 次增长是不同的局部质量尺度。

</div>

## 第九十二章

<div data-mb-solution="ch92-ex01-answer" data-mb-for="ch92-ex01">

此时 $H$ 恒为零，(92.3) 各自变为 $m_a(z)=(d_a-z)^{-1}$，恰是 $\delta_{d_a}$ 的 Stieltjes 变换。整体极限谱为 $\sum_a c_a\delta_{d_a}$，与确定对角矩阵的组比例直接计数相同。定理只要求方差矩阵非负对称，允许全为零；上半平面解也显然唯一。

</div>

<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

方程分离为 $m_1=(d_1-z-s_{11}c_1m_1)^{-1}$、$m_2=(d_2-z-s_{22}c_2m_2)^{-1}$。每个都是方差参数 $s_{aa}c_a$ 的平移半圆变换方程，因此 $\mu_a$ 是中心 $d_a$、半径 $2\sqrt{s_{aa}c_a}$ 的半圆分布。整体极限为 $c_1\mu_1+c_2\mu_2$。这与矩阵本身分裂成两个不同维数且独立的 GUE 缩放块一致。

</div>

<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

所有分量的右端均为 $(d-z-s\sum_b c_bm_b)^{-1}$，故必须相同。记共同值为 $m$，因 $\sum_b c_b=1$，方程化为 $m=(d-z-sm)^{-1}$。这是中心 $d$、谱方差 $s$ 的半圆变换，极限密度为 $(2\pi s)^{-1}\sqrt{4s-(x-d)^2}\mathbf1_{\{|x-d|<2\sqrt s\}}$。总谱与每组局部谱相同。

</div>

<div data-mb-solution="ch92-ex04-answer" data-mb-for="ch92-ex04">

第一组二阶矩的期待极限为 $0^2+2/3+2/3=4/3$；第二组为 $1^2+1/3+8/3=4$。按组比例加权，整体二阶矩为 $(1/3)(4/3)+(2/3)4=28/9$。这里二阶矩收敛也可由高斯各组的四阶矩一致控制得到：对固定有限块的高斯矩阵展开归一化四阶迹可用 Wick 配对与有限方差上界使其期待一致有界，再用截断转移二阶矩。

</div>

<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

第 $a$ 行 $S$ 全为零时，(92.3) 给 $m_a=(d_a-z)^{-1}$，虚部为 $\eta/((d_a-\operatorname{Re}z)^2+\eta^2)>0$，且该分量确定。唯一性证明中的左端 $|m_a\tilde m_a|\sum_bS_{ab}h_b$ 此时为零，严格小于 $h_a>0$，所以没有问题。一般行的严格缩短来自 (92.4) 中的正 $\eta$，若直接设 $\eta=0$，只能得到非严格不等式，最大值论证未必能够矛盾；边界唯一性需要进一步的分析。

</div>

## 第九十三章

<div data-mb-solution="ch93-ex01-answer" data-mb-for="ch93-ex01">

$|\Delta|=|1/4-3/4|=1/2$，故零原子质量一半。$r_-=|\sqrt{1/4}-\sqrt{3/4}|=(\sqrt3-1)/2$，$r_+=(1+\sqrt3)/2$。两段连续谱为 $[-r_+,-r_-]$ 与 $[r_-,r_+]$，总质量为 $1-|\Delta|=1/2$。较大组是第二组，局部原子质量 $(b-a)/b=(1/2)/(3/4)=2/3$，加权后为 $(3/4)(2/3)=1/2$。

</div>

<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

$a=b=1/2$ 时，交换两个分量仍给同一 Dyson 方程，而上半平面解唯一，故 $m_1=m_2=m$。标量式为 $m=-1/(z+m/2)$，对应方差 $1/2$ 的中心半圆律，半径 $2\sqrt{1/2}=\sqrt2$。这与 (93.4) 中 $r_-=0,r_+=\sqrt2$ 所得密度 $\pi^{-1}\sqrt{2-x^2}$ 一致。

</div>

<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

$A_n(x,y)=(Xy,X^*x)$，所以零空间为 $\ker X^*\oplus\ker X$。若 $n_1<n_2$ 且 $X$ 几乎必然满行秩 $n_1$，则 $\ker X^*=\{0\}$，而 $\dim\ker X=n_2-n_1$，全部零向量都位于第二组。该组局部原点质量为 $(n_2-n_1)/n_2$，当 $n_1/n\to a<b$ 时趋于 $(b-a)/b$，符合 (93.5)。

</div>

<div data-mb-solution="ch93-ex04-answer" data-mb-for="ch93-ex04">

第九十二章局部二阶矩期待公式给第一组二阶矩极限 $s_{12}b=b$，第二组 $s_{21}a=a$，总谱按 $a,b$ 加权为 $2ab$。有限矩阵整体二阶迹是 $n^{-1}\operatorname{Tr}A_n^2=2\operatorname{Tr}XX^*/n$，其期待等于 $2n_1n_2/n^2$，也趋于 $2ab$。两组相应二阶矩分别衡量每组坐标从对面组收到的方差总量，组比例不等时一般不同；统一高斯四阶矩界及弱收敛使这些二阶矩期待极限也是确定极限测度的二阶矩。

</div>

<div data-mb-solution="ch93-ex05-answer" data-mb-for="ch93-ex05">

记 $\delta=a-1/2$，则 $b=1/2-\delta$，零原子质量恰为 $2|\delta|$。又
$$
r_-=\frac{|a-b|}{\sqrt a+\sqrt b}=\frac{2|\delta|}{\sqrt a+\sqrt b}\sim\sqrt2|\delta|,
$$
因为分母趋于 $\sqrt2$。二者都线性趋零，但此时外端点 $r_+\to\sqrt2$，总谱二阶矩趋于 $1/2$，所以得到的是半径 $\sqrt2$ 的半圆律，并非方差一、半径二的标准半圆。

</div>

## 第九十四章

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

标量偶阶高斯矩为 $(2p-1)!!$，故 $\mathbb E\operatorname{Tr}X^{2p}=(2p-1)!!\operatorname{Tr}B^{2p}$，此时 $V=B^2$。第一上界用 $\operatorname{Tr}B^{2p}\le n\|B\|^{2p}$，当所有特征值的模均等于 $\|B\|$ 时取等（含 $B=0$）。第二上界为 $(2p-1)^p\operatorname{Tr}B^{2p}$，常数一般较松，但保留了具体谱分布。

</div>

<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

两矩阵平方均为 $I_2$，且 $B_1B_2+B_2B_1=0$，故 $V=2I_2$、$v=2$、$X^2=(g_1^2+g_2^2)I_2$。独立性和高斯四阶矩三给 $\mathbb E\operatorname{Tr}X^4=2(3+2+3)=16$。第一上界为 $3\cdot 2\cdot2^2=24$，第二上界为 $3^2\operatorname{Tr}(4I_2)=72$，两者均有效但不等于精确值。

</div>

<div data-mb-solution="ch94-ex03-answer" data-mb-for="ch94-ex03">

$X=\operatorname{diag}(g_1,\ldots,g_n)$，其范数为 $\max_i|g_i|$，且 $V=\sum_i e_ie_i^*=I_n$。随机符号和为 $Y=\operatorname{diag}(\epsilon_1,\ldots,\epsilon_n)$，任意样本中范数恒一。通用的 (94.5) 期望界 $\sqrt{\pi\log(2n)}$ 仍有效，但不紧；对角符号的特殊结构使它不需要通用的对数因子。

</div>

<div data-mb-solution="ch94-ex04-answer" data-mb-for="ch94-ex04">

把 Gaussian 尾上界的右端设为 $\delta$，得 $t_G=\sqrt{2v\log(2n/\delta)}$。同理 Rademacher 上界对应 $t_R=\sqrt{\pi v\log(2n/\delta)}$。因此两者分别以至少 $1-\delta$ 的概率范数不超过这些值；后一统一上界的常数平方根较前者多出 $\sqrt{\pi/2}$ 倍，来自高斯绝对值均值的比较，而非声称随机符号真实范数必较大。

</div>

<div data-mb-solution="ch94-ex05-answer" data-mb-for="ch94-ex05">

对任意 $u\in\ker V$，有 $\sum_i\|B_i u\|^2=u^*Vu=0$，故每个 $B_i u=0$。由于 $B_i$ Hermitian，对任意 $w\perp\ker V$ 及 $u\in\ker V$，$\langle u,B_iw\rangle=\langle B_iu,w\rangle=0$，故其正交补不变。将每个矩阵限制在这个 $r$ 维子空间上，随机和在其余子空间为零，范数不变，平方和的有效范数仍为 $v$。应用同一证明即可把有效维数从 $n$ 改成 $r$。

</div>

## 第九十五章

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

直接乘积得到 $(xx^*)(xx^*)=x(x^*x)x^*=\|x\|^2B$。对任意 $u$，$u^*B^2u=\|x\|^2|x^*u|^2\le L |x^*u|^2=u^*(LB)u$，故半定序不等式成立。$x=0$ 时 $B=0$，两式都是零矩阵等式。

</div>

<div data-mb-solution="ch95-ex02-answer" data-mb-for="ch95-ex02">

由 (95.2)，$e\le q+\sqrt q$，其中 $q=4\pi n\log(2n)/m$。令 $q\le\varepsilon^2/4$，则 $\sqrt q\le\varepsilon/2$，且 $q\le\varepsilon/4$（因为 $\varepsilon\le1$），相加不超过 $\varepsilon$。所以
$$
m\ge \frac{16\pi n\log(2n)}{\varepsilon^2}
$$
（取上整）是一个显式充分条件。

</div>

<div data-mb-solution="ch95-ex03-answer" data-mb-for="ch95-ex03">

$q=4\pi n\log(2n)/m=O(1/\log n)$，所以 $q+\sqrt q=O((\log n)^{-1/2})$。对固定 $\delta>0$，Markov 给以至少 $1-\delta$ 的概率误差至多 $O(\delta^{-1}(\log n)^{-1/2})$。因为 $\log n\to\infty$，期待误差及这一固定失败概率阈值均趋零，因而谱依概率趋近一。

</div>

<div data-mb-solution="ch95-ex04-answer" data-mb-for="ch95-ex04">

固定 $j$ 时 $N_j\sim\operatorname{Bin}(m,1/n)$，故 $(n/m)N_j$ 的均值为一，方差为 $(n/m)^2m(1/n)(1-1/n)=(n-1)/m$。若 $m/n\to\infty$，该方差趋零，但全部 $n$ 个坐标的同时控制是规模随 $n$ 变化的问题，单个方差界不足以排除至少一个坐标未出现；定理 95.4 正说明在某些 $m/n\to\infty$ 但 $m<(1-\eta)n\log n$ 的序列中，零特征值仍几乎必然出现。

</div>

<div data-mb-solution="ch95-ex05-answer" data-mb-for="ch95-ex05">

有 $\log\mathbb EZ=\log n+m_n\log(1-1/n)$。代入 $m_n=n\log n-cn+O(1)$ 与 $\log(1-1/n)=-1/n+O(n^{-2})$，得 $\log\mathbb EZ=c+O(\log n/n)\to c$，故 $\mathbb EZ\to e^c$。定理证明中的 $\operatorname{Var}(Z)\le\mathbb EZ$ 仍成立，于是
$$
\limsup\Pr(\widehat\Sigma\text{ 可逆})=\limsup\Pr(Z=0)\le\limsup 1/\mathbb EZ=e^{-c}.
$$
这是一个上界，不是等式；临界窗口需进一步研究 $Z$ 的分布而不是仅用一、二阶矩。

</div>

## 第九十六章

<div data-mb-solution="ch96-ex01-answer" data-mb-for="ch96-ex01">

$\mathbb E X^2=B^2$，而 $\mathbb E e^{\theta X}=(e^{\theta B}+e^{-\theta B})/2=\cosh(\theta B)$。由谱分解对任意 $|\lambda|\le L$ 的特征值应用引理 96.1 的标量界，得 $\cosh(\theta\lambda)\le1+g_L(\theta)\lambda^2$，即 $\cosh(\theta B)\preceq I+g_L(\theta)B^2\preceq e^{g_L(\theta)\|B\|^2}I$。最后的标量化在方向不同或 $L$ 较粗时可能损失明显。

</div>

<div data-mb-solution="ch96-ex02-answer" data-mb-for="ch96-ex02">

$k=2$ 时 $2!=2\cdot3^0$，每次将 $k$ 加一，左端新乘因子 $k+1\ge3$，因此 $k!\ge2\cdot3^{k-2}$。由指数级数，
$$
g_L(\theta)\le\frac{\theta^2}{2}\sum_{j\ge0}(\theta L/3)^j
=\frac{\theta^2}{2(1-\theta L/3)}.
$$
这一步使用几何级数收敛，必须有 $\theta L/3<1$；若不满足，原指数级数仍收敛，但此比较不能得到所写的有限上界。

</div>

<div data-mb-solution="ch96-ex03-answer" data-mb-for="ch96-ex03">

每项 $\mathbb EX_i^2=B^2$，故 $v=mL^2$。由定理 96.3，
$$
\Pr(\|S\|\ge t)\le\min(1,2n e^{-t^2/(2(mL^2+Lt/3))}).
$$
实际上 $S=(\sum_i\epsilon_i)B$，范数精确等于 $L|\sum_i\epsilon_i|$，即 $L$ 乘一维随机符号和的绝对值。因此对这个可交换且共方向的特例可应用更好的标量浓缩，而通用矩阵界仍正确。

</div>

<div data-mb-solution="ch96-ex04-answer" data-mb-for="ch96-ex04">

每个 $\mathbb E X_i^2=e_ie_i^*$，算子范数一，故标量预算为 $v=n$；方差矩阵总和为 $I_n$，算子范数却为一。本文的迹指数累积在每一步用标量单位阵替代该项的方差方向，所以证明只提供 $v=n$ 的估计。这个例子表明两种预算一般不等价；要获得总矩阵方差作为参数的更强不等式需要额外工具或特殊结构。

</div>

<div data-mb-solution="ch96-ex05-answer" data-mb-for="ch96-ex05">

将不等式写成 $t^2-(2Lh/3)t-2vh\ge0$，最小非负根为
$$
t_*=\frac{Lh}{3}+\sqrt{(Lh/3)^2+2vh}.
$$
由 $\sqrt{u^2+w^2}\le u+w$（$u,w\ge0$）得到 $t_*\le2Lh/3+\sqrt{2vh}$，即推论 96.4 给的阈值。选择较大的简式便于分辨方差项和单项幅度项。

</div>

## 第九十七章

<div data-mb-solution="ch97-ex01-answer" data-mb-for="ch97-ex01">

期待矩阵为 $pLI$，且指数的期待为 $[(1-p)+pe^{\theta L}]I=[1+p(e^{\theta L}-1)]I$。弦线在端点 $0,L$ 本来取等，故第一步恰好等式。后续将其用 $\exp(p(e^{\theta L}-1))I$ 上界，是标量 $1+u\le e^u$；除 $u=0$ 等退化情况外不等式严格。

</div>

<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

取 $L=n$、相对误差 $\varepsilon=0.1$、失败概率 $\zeta=0.01$。式 (97.6) 的充分条件为
$$
m\ge \frac{3n}{(0.1)^2}\log(2n/0.01)
=300n\log(200n).
$$
取上整即可。由于 $\Sigma=I_n$，半定序 $(1-\varepsilon)I\preceq\widehat\Sigma\preceq(1+\varepsilon)I$ 恰等价于全部特征值落在指定区间内。

</div>

<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

$\|\Sigma^{-1/2}x_i\|^2=x_i^*\Sigma^{-1}x_i\le\|\Sigma^{-1}\|\,\|x_i\|^2\le B/\lambda_*$，故可取 $L=B/\lambda_*$。相对误差 $\varepsilon$、失败概率 $\zeta$ 的充分样本量为 $3B\log(2n/\zeta)/(\lambda_*\varepsilon^2)$。如果真实样本向量在最小方差方向上的分量受更强的约束，白化范数可有较小上界；(97.6) 直接随 $L$ 线性缩放，故应优先使用更精确的白化界。

</div>

<div data-mb-solution="ch97-ex04-answer" data-mb-for="ch97-ex04">

将 $\delta=1/4$ 代入 (97.7)，得到
$$
\tfrac45 u^*\Sigma^{-1}u\le u^*\widehat\Sigma^{-1}u\le\tfrac43 u^*\Sigma^{-1}u.
$$
由 (97.8)，归一化对数行列式差介于 $\log(3/4)$ 与 $\log(5/4)$。这些是同时对全部向量及整体行列式的确定不等式，成立于同一个已控制概率的相对谱事件中。

</div>

<div data-mb-solution="ch97-ex05-answer" data-mb-for="ch97-ex05">

坐标抽样模型 $\Sigma=I$、$\|x\|^2=n$，故 $L=n$。若 $m\ge c n\log n$，对 $n>1$，(97.5) 的失败概率上界为 $2n e^{-c\delta^2\log n/3}=2n^{1-c\delta^2/3}$。要求其不超过 $\zeta$，例如取
$$
c\ge \frac{3}{\delta^2}\left(1+\frac{\log(2/\zeta)}{\log n}\right).
$$
此条件保证所有坐标的出现次数都相对接近 $m/n$，并非仅保证每个坐标至少出现一次。前者需要更高的样本量（尤其若 $\delta$ 小），后者只是集齐事件，故门槛常数不应相互等同。

</div>

## 第九十八章

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

换位固定标准张量基 $e_i\otimes e_j$ 当且仅当 $i=j$，这样的基向量共有 $n$ 个，故迹为 $n$。恒等算子和换位算子均为维数 $n^2$ 空间上的酉矩阵，Hilbert–Schmidt 范数平方为 $n^2$（范数为 $n$）；二者内积为 $\operatorname{Tr}(I^*P_{(12)})=n$。这组成 (98.1) 的二阶 Gram 阵。

</div>

<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

对于 $|U_{11}|^4$，两组指标各自重复一次，所有置换对都使 Kronecker 因子为一，故期待为 $2/(n^2-1)-2/[n(n^2-1)]=2/[n(n+1)]$。对于 $|U_{11}|^2|U_{12}|^2$，行指标均为一，行置换有两种，而列指标 $(1,2)$ 强制列置换为恒等，故期待为 $1/(n^2-1)-1/[n(n^2-1)]=1/[n(n+1)]$。

</div>

<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

未共轭部分的行、列指标均为 $(1,2)$，共轭部分的行指标为 $(1,2)$、列指标为 $(2,1)$。公式中行置换强制为恒等，列置换强制为换位，故只有 Gram 逆的非对角项，结果 $-1/[n(n^2-1)]$。被积量本身是四个复条目的交错乘积，并非模平方或其他非负量，因此负的实期望没有矛盾。

</div>

<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

恒等置换循环数三，和恒等位置相交的元素为 $n^3$；换位循环数二，元素为 $n^2$；三循环循环数一，元素为 $n$。$S_3$ 中有一个恒等、三个换位、两个三循环，所以该行元素和为 $n^3+3n^2+2n=n(n+1)(n+2)$。

</div>

<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

任一标准张量基 $e_{i_1}\otimes\cdots\otimes e_{i_k}$ 当 $k>n$ 时必有两个相等指标。交换这两个位置的换位 $\rho$ 不改变该基向量；在交错和中，将每一 $\sigma$ 与 $\sigma\rho$ 成对，它们作用的结果相同且符号相反，故抵消。由于所有标准张量基都被送到零，完全反对称算子恒零。这是置换算子的一个非平凡线性关系，故 $k>n$ 时不具有本章所用的普通 Gram 逆。

</div>

## 第九十九章

<div data-mb-solution="ch99-ex01-answer" data-mb-for="ch99-ex01">

对于对角项，置换距离为零，精确系数 $1/(n^2-1)=n^{-2}(1+O(n^{-2}))$。对于非对角项，两个不同置换的相对置换为换位，故距离一；精确系数 $-1/[n(n^2-1)]=O(n^{-3})$。两者分别与引理 99.1 给的 $n^{-k-d}$ 阶匹配。

</div>

<div data-mb-solution="ch99-ex02-answer" data-mb-for="ch99-ex02">

此时唯一置换为恒等，Gram 逆值 $W=1/n$。式 (99.2) 给未归一化迹的期待 $\mathbb E\operatorname{Tr}(AUBU^*)=\operatorname{Tr}A\operatorname{Tr}B/n$。除以 $n$ 得 $\mathbb E\operatorname{tr}_n(AUBU^*)=\operatorname{tr}_n A\,\operatorname{tr}_n B$。若任一矩阵无迹，期待为零，另一矩阵的内部谱不影响此结论。

</div>

<div data-mb-solution="ch99-ex03-answer" data-mb-for="ch99-ex03">

无迹条件使 $\gamma\sigma^{-1}$ 不能为恒等（否则两个单点），故取 $\sigma=\mathrm{id}$；同理 $\tau$ 必须为换位。唯一系数为 $W_{\mathrm{id},(12)}=-1/[n(n^2-1)]$，循环迹为 $\operatorname{Tr}(A^2)\operatorname{Tr}(B^2)$。除以归一化的 $n$ 得
$$
\mathbb E\operatorname{tr}_n(AUBU^*AUBU^*)=-\frac{\operatorname{tr}_n(A^2)\operatorname{tr}_n(B^2)}{n^2-1}.
$$
若二者范数有界，此式为 $O(n^{-2})$，从而与渐近自由的零极限期待一致。

</div>

<div data-mb-solution="ch99-ex04-answer" data-mb-for="ch99-ex04">

将 $A_n^2$ 和 $B_n^2$ 分别减去 $\operatorname{tr}_n(A_n^2)I$、$\operatorname{tr}_n(B_n^2)I$ 得有限尺寸中心化矩阵，两者范数仍一致有界。展开乘积归一化迹，两个交叉的单中心化项恰为零，而中心化交替迹由定理 99.3 几乎必然趋零。剩余为 $\operatorname{tr}_n(A_n^2)\operatorname{tr}_n(B_n^2)\to s_A s_B$，即所求极限。

</div>

<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

迹循环性将三块词改写为 $A^2UBU^*$ 的迹。令 $a_{2,n}=\operatorname{tr}_n(A^2)$，分解为 $(A^2-a_{2,n}I)UBU^*+a_{2,n}UBU^*$。第一项在用有限尺寸中心化处理 $B$ 后，是偶数块的中心化交替词，极限为零；由于极限中心化与有限尺寸中心化差趋零，替换不改变极限。第二项的归一化迹为 $a_{2,n}\operatorname{tr}_n B\to0$，因为 $a_{2,n}$ 有界且 $B$ 已按极限迹中心化。故总极限为零，正好体现奇数块合并后剩余单块中心化的归纳逻辑。

</div>

## 第一百章

<div data-mb-solution="ch100-ex01-answer" data-mb-for="ch100-ex01">

四位置的全块分拆一个、四单点一个；大小三和一的分拆有四个（选择其单点）；大小二和两个单点有六个（任选一对）；大小二和二的三种候选配对中只有交叉的 $(1,3),(2,4)$ 应排除，剩两个。相乘各块的累积量，得到 $\kappa_4+4\kappa_3\kappa_1+2\kappa_2^2+6\kappa_2\kappa_1^2+\kappa_1^4$，与 (100.2) 相同。

</div>

<div data-mb-solution="ch100-ex02-answer" data-mb-for="ch100-ex02">

只有二阶自由累积量时，(100.3) 为 $M=1+t^2M^2$。比较逐阶系数得 $m_0=1$，奇数矩全为零，$m_2=1$，$m_4=2$，$m_6=2m_4+m_2^2=5$。在 (100.1) 中，除全部块大小为二以外没有非零贡献，因此这些数正是相应长度不交叉配对的计数，也就是半圆律的 Catalan 偶阶矩。

</div>

<div data-mb-solution="ch100-ex03-answer" data-mb-for="ch100-ex03">

代入 $\kappa_r=\gamma^{r-1}$ 得
$$
m_1=1,\quad m_2=1+\gamma,\quad m_3=1+3\gamma+\gamma^2,\quad
m_4=1+6\gamma+6\gamma^2+\gamma^3.
$$
四阶中 $\kappa_4=\gamma^3$，$4\kappa_3\kappa_1+2\kappa_2^2=6\gamma^2$，另外 $6\kappa_2\kappa_1^2=6\gamma$。这与样本协方差树矩的前几项相同。

</div>

<div data-mb-solution="ch100-ex04-answer" data-mb-for="ch100-ex04">

对 $\mu'$ 为 $a+b x$ 的像测度，有 $G_{\mu'}(z)=b^{-1}G_\mu((z-a)/b)$。因此在零附近的局部逆 $G_{\mu'}^{-1}(w)=a+bG_\mu^{-1}(bw)$，减去 $1/w$ 得 $\mathcal R_{\mu'}(w)=a+b\mathcal R_\mu(bw)$。比较系数，一阶累积量变成 $a+b\kappa_1$，$r\ge2$ 时变成 $b^r\kappa_r$。该公式也允许负的 $b$，因为只在无穷远与零附近讨论解析变换。

</div>

<div data-mb-solution="ch100-ex05-answer" data-mb-for="ch100-ex05">

由 (100.4) 有 $z=1/G+a$，所以在无穷远邻域 $G(z)=1/(z-a)$。其 Laurent 级数给各阶矩 $m_k=a^k$。概率测度满足 $\int(x-a)^2d\mu(x)=m_2-2am_1+a^2=0$，被积函数非负且仅在 $a$ 为零，故 $\mu$ 必为点质量 $\delta_a$，与直接反演一致。

</div>

## 第一百零一章

<div data-mb-solution="ch101-ex01-answer" data-mb-for="ch101-ex01">

第二阶递归为 $\kappa_2(x,y)=\varphi(xy)-\varphi(x)\varphi(y)=\varphi((x-\varphi(x)1)(y-\varphi(y)1))$。自由独立的两子代数中，两个经过中心化的交替因子乘积迹为零，因此 $\kappa_2(x,y)=0$。反过来该混合二阶累积量为零恰等价于这两个中心化变量相乘的迹为零；要推出完全自由性则仍需所有阶数的消去。

</div>

<div data-mb-solution="ch101-ex02-answer" data-mb-for="ch101-ex02">

三位置合并 $1,2$ 后若要成为全块，原分拆可为全块 $\{1,2,3\}$，也可为 $\{1,3\},\{2\}$ 或 $\{1\},\{2,3\}$。若第三点孤立且其他两点已经同块，压缩后仍孤立，不满足要求；全单点也不满足。故
$$
\kappa_2(ab,c)=\kappa_3(a,b,c)+\kappa_2(a,c)\kappa_1(b)
+\kappa_1(a)\kappa_2(b,c).
$$
亦可将 $\kappa_2(ab,c)=\varphi(abc)-\varphi(ab)\varphi(c)$ 用 (101.1) 展开直接核对。

</div>

<div data-mb-solution="ch101-ex03-answer" data-mb-for="ch101-ex03">

两者的 R 变换分别为 $s w,t w$，由 (101.4) 得和的变换 $(s+t)w$。它仅有二阶自由累积量 $s+t$，其余阶均为零。因此和是中心零、方差 $s+t$ 的半圆律；由不交叉配对的两种四阶配对，四阶矩为 $2(s+t)^2$。若 $s+t=0$，则退化为零点质量。

</div>

<div data-mb-solution="ch101-ex04-answer" data-mb-for="ch101-ex04">

单个 MP 的 R 变换为 $1/(1-\gamma w)$，故和的变换为 $2/(1-\gamma w)$，前三阶自由累积量依次为 $2,2\gamma,2\gamma^2$。使用练习 100.4 的缩放公式，将该和乘 $1/2$，得到变换
$$
\tfrac12\,\frac{2}{1-\gamma w/2}=\frac1{1-(\gamma/2)w}.
$$
因此归一化的和恰具有参数 $\gamma/2$ 的 MP 分布矩。

</div>

<div data-mb-solution="ch101-ex05-answer" data-mb-for="ch101-ex05">

因中心化，两个变量的一阶累积量均为零。对 $xyxy$，任何非零同色分拆必须没有单点且每块同色；唯一可行的两对为 $\{1,3\}$ 与 $\{2,4\}$，却相互交叉，故不存在满足要求的不交叉分拆，联合矩为零。对 $xxyy$，唯一非单点同色不交叉分拆为 $\{1,2\}$、$\{3,4\}$，其贡献 $\kappa_2(x)\kappa_2(y)=1$，所以联合矩为一。

</div>

## 第一百零二章

<div data-mb-solution="ch102-ex01-answer" data-mb-for="ch102-ex01">

若所有无横线顶点各自成单点，则没有任何弦阻隔，圆盘仅一个区域，所有带横线位置属于同一个补块。相反无横线顶点同属一块时，所作链恰有 $k-1$ 条弦，分成 $k$ 个区域，每个区域恰含一个带横线位置，补分拆就是完全单点。$k=1$ 时二者相同；$k=2,3$ 时也分别给 $k+1$ 的两块数之和。

</div>

<div data-mb-solution="ch102-ex02-answer" data-mb-for="ch102-ex02">

原圆周顺序为 $1,\bar1,2,\bar2,3,\bar3$，唯一无横线弦连接位置 $1,2$。它把 $\bar1$ 与其余带横线位置分开，故
$$
K(\pi)=\{\{\bar1\},\{\bar2,\bar3\}\}.
$$
$\pi$ 的块数二，$K(\pi)$ 块数也是二，合计四，符合 $k+1=4$。

</div>

<div data-mb-solution="ch102-ex03-answer" data-mb-for="ch102-ex03">

$k=2$ 的不交叉分拆有全块和两个单点，二者互为补。故 (102.2) 给
$$
\varphi(xyxy)=\kappa_2(x)m_1(y)^2+\kappa_1(x)^2m_2(y).
$$
再用 $\kappa_1(x)=m_1(x)$、$\kappa_2(x)=m_2(x)-m_1(x)^2$，得到
$$
m_2(x)m_1(y)^2+m_1(x)^2m_2(y)-m_1(x)^2m_1(y)^2.
$$
该表达对交换 $x,y$ 也保持不变，与迹循环性相容。

</div>

<div data-mb-solution="ch102-ex04-answer" data-mb-for="ch102-ex04">

(102.3) 的一阶只有单块项 $m_1(y)=1$。二阶有全块与两个单点，得 $m_2(y)+m_1(y)^2=2+1=3$。三阶为单块、三种一对一单点及全单点，故为 $m_3(y)+3m_2(y)m_1(y)+m_1(y)^3=5+6+1=12$。等价地，$M_y=1+tM_y^2$，代入 (102.5) 得 $M_{xy}=1+tM_{xy}^3$；逐次比系数，得到 $1,3,12$ 的同一前三阶矩。

</div>

<div data-mb-solution="ch102-ex05-answer" data-mb-for="ch102-ex05">

因为 $y=a1$，其 $k$ 阶矩为 $a^k$。由 (102.4)，乘积的自由累积量为 $\kappa_k(xy)=a^k$。而 $xy=ax$，多线性给 $\kappa_k(ax)=a^k\kappa_k(x)$，单位 MP 的每阶自由累积量恰为一，故得到同一值。这里该标量代数与另一代数的自由性成立，因为标量中的中心化元素只能为零。

</div>

## 第一百零三章

<div data-mb-solution="ch103-ex01-answer" data-mb-for="ch103-ex01">

用 $m_{2,k}=\binom{3k}{k}/(2k+1)$ 依次得 $1,3,12,55$。又 $M_2=1+tM_2^3$，比较 $t,t^2,t^3$ 系数分别为 $m_{2,1}=1$、$m_{2,2}=3m_{2,1}=3$、$m_{2,3}=3m_{2,2}+3m_{2,1}^2=12$，与直接公式一致。

</div>

<div data-mb-solution="ch103-ex02-answer" data-mb-for="ch103-ex02">

由 Fuss–Catalan 公式，$m_{d,1}=(d+1)/(d+1)=1$，$m_{d,2}=\binom{2d+2}{2}/(2d+1)=d+1$，故方差 $d$。因此因子数增加时正实轴奇异值平方的均值保持一，分布的二阶离散程度却增大；而第七十五章对于复平面特征值绝对平方的极限均值为 $1/(d+1)$，说明这两个谱统计不能互换。

</div>

<div data-mb-solution="ch103-ex03-answer" data-mb-for="ch103-ex03">

由 Stirling，$\log\binom{(d+1)k}{k} = k[(d+1)\log(d+1)-d\log d]+O_d(\log k)$，而分母 $dk+1$ 的对数仅为 $O_d(\log k)$。所以 $k^{-1}\log m_{d,k}$ 趋于 $(d+1)\log(d+1)-d\log d$，取指数得 $(d+1)^{d+1}/d^d$。非负紧支撑测度的支撑右端等于该矩根极限。因此 $d=1,2,3$ 的右端依次为 $4,27/4,256/27$。

</div>

<div data-mb-solution="ch103-ex04-answer" data-mb-for="ch103-ex04">

由推论的等式及已知 $u_s\to0$，
$$
\frac{u_s}{s^{1/(d+1)}}=(1-u_s)^{1/(d+1)}\longrightarrow1.
$$
它给出了负实轴上的原点附近 Stieltjes 变换的精确增长量级：$-G(-s)=u_s/s\sim s^{-d/(d+1)}$。无零原子只断言 $u_s\to0$，不说明其下降速率；上式则定量反映零附近存在很强的连续小奇异值贡献。

</div>

<div data-mb-solution="ch103-ex05-answer" data-mb-for="ch103-ex05">

取确定正半定对角阵 $D_n$，其有界谱分布趋于 $\mu_1$（例如均匀分位点离散化）。令两个因子 $A_{1,n}=A_{2,n}=D_n^{1/2}$，则各自 Gram 都是 $D_n$，谱满足既定边缘极限；但乘积 $P_{2,n}=D_n$，所以乘积 Gram 为 $D_n^2$。它的二阶谱矩极限是 $\mu_1$ 的四阶矩 $14$，而自由乘积的二阶矩应为三。二者不同，说明各自谱信息不能决定乘积谱，独立酉旋转或相应自由性条件是证明中的关键。

</div>

## 第一百零四章

<div data-mb-solution="ch104-ex01-answer" data-mb-for="ch104-ex01">

记 $\chi_x(w)=a_1w+a_2w^2+a_3w^3+O(w^4)$，则一次与二次项给 $a_1=1/m_1$、$a_2=-m_2/m_1^3$。三次项满足 $m_1a_3+2m_2a_1a_2+m_3a_1^3=0$，故
$$
a_3=\frac{2m_2^2-m_1m_3}{m_1^5},
\qquad
[w^2]S_x=a_2+a_3=\frac{2m_2^2-m_1m_3-m_1^2m_2}{m_1^5}.
$$
只需前三个矩，其中第一矩必须非零。这与反函数递推每阶只使用对应阶数以内的矩一致。

</div>

<div data-mb-solution="ch104-ex02-answer" data-mb-for="ch104-ex02">

该分布的 $k$ 阶矩为 $pb^k$（$k\ge1$），故 $\psi(t)=pbt/(1-bt)$。由 $w(1-bt)=pbt$ 解得 $\chi(w)=w/[b(p+w)]$，于是 $S(w)=(1+w)/[b(p+w)]$。当 $p=1$，变量恒等于 $b$，S 变换为 $1/b$。当 $p\downarrow0$，分布趋于 $\delta_0$，但 $S(0)=1/(bp)$ 发散；零均值极限不满足定义的必要假设，不能把这个过程当成零点附近具有有限解析极限。

</div>

<div data-mb-solution="ch104-ex03-answer" data-mb-for="ch104-ex03">

写 $x=a+X,\ y=b+Y$，其中 $a=\varphi(x),b=\varphi(y),\varphi(X)=\varphi(Y)=0$。把四因子展开，单中心化项为零，异色双项为零，三中心化项或本身交替而为零，或可把相邻同色元素乘起来再中心化，以自由性消去。四中心化项 $XYXY$ 也为零。仅余常数与同色双项：
$$
\varphi(xyxy)=a^2b^2+b^2\varphi(X^2)+a^2\varphi(Y^2)
=b^2m_2(x)+a^2m_2(y)-a^2b^2.
$$
因 $m_1(xy)=ab$，则 $S_{xy}$ 的一次项是 $[2a^2b^2-b^2m_2(x)-a^2m_2(y)]/(a^3b^3)$。而 $S_xS_y$ 的一次项为 $(a^2-m_2(x))/(a^3b)+(b^2-m_2(y))/(ab^3)$，两者一致。

</div>

<div data-mb-solution="ch104-ex04-answer" data-mb-for="ch104-ex04">

前三矩 $1,2,5$ 代入习题 104.1 给 $S_x=1-w+(8-5-2)w^2+O(w^3)=1-w+w^2+O(w^3)$。MP 参数二给 $S_y=(1+2w)^{-1}=1-2w+4w^2+O(w^3)$，故 $S_{xy}=1-3w+7w^2+O(w^3)$。由常数项知乘积的一阶矩一；由一次项 $1-m_2=-3$ 知 $m_2=4$。二次项为 $2m_2^2-m_3-m_2=7$，解得 $m_3=32-4-7=21$。这个计算只用前三阶矩和自由乘法定理。

</div>

<div data-mb-solution="ch104-ex05-answer" data-mb-for="ch104-ex05">

参数一 MP 的一阶矩为一，二阶矩为二，由定义或 (104.2) 有 $S_{xy}(0)=1/\varphi(x^2)=1/2$；而 $S_x(0)S_y(0)=1\cdot1=1$。可见自由独立性不可删去。实际上取中心化元素 $X=x-1$ 分别视为来自两个变量的子代数，期待 $\varphi(X^2)=m_2(x)-m_1(x)^2=1$，而若两子代数自由独立，这个二块交替乘积的期待应该为零。

</div>

## 第一百零五章

<div data-mb-solution="ch105-ex01-answer" data-mb-for="ch105-ex01">

令 $a_0=1,a_j=\gamma_j$。在 $\prod_{j=0}^d(1+a_j u)^3$ 中取二次系数，可以在某个因子选二次项 $3a_j^2$，也可以在两个不同因子各选一次项，贡献 $9a_i a_j$。除以三得 $m_3=\sum_{j=0}^d a_j^2+3\sum_{0\le i<j\le d}a_i a_j$。当所有参数为一，这等于 $(d+1)+3d(d+1)/2=(d+1)(3d+2)/2$，与 $\binom{3(d+1)}3/(3d+1)$ 一致。

</div>

<div data-mb-solution="ch105-ex02-answer" data-mb-for="ch105-ex02">

三个边缘谱的零原子分别为 $0,2/3,4/5$，所以 (105.4) 给 $\nu(\{0\})=4/5$，不是将两个正值相加。矩式给 $m_1=1$，$m_2=1+1/2+3+5=19/2$，故方差为 $17/2$。这与有限维秩不能超过维数最小的因子相一致；但最大零原子恰为 $4/5$ 的等号是自由乘积的额外性质。

</div>

<div data-mb-solution="ch105-ex03-answer" data-mb-for="ch105-ex03">

此时 $\ell=2$，$C=(1-1/4)(1-1/2)=3/8$。由 (105.7)，
$$
\lim_{s\downarrow0}u_s/s^{1/3}=(8/3)^{1/3},
\qquad -G_\nu(-s)=u_s/s\sim (8/3)^{1/3}s^{-2/3}.
$$
若存在 $a>0$ 使整个概率测度支撑在 $[a,\infty)$，则 $u_s\le s/a$，从而 $u_s/s^{1/3}\to0$，与所求严格正极限矛盾。因此零虽非原子，却属于支撑。

</div>

<div data-mb-solution="ch105-ex04-answer" data-mb-for="ch105-ex04">

式 (105.6) 给 $(1-1/2)^2(1-1/3)^2=(1/4)(4/9)=1/9$。有限维下，对任意单位向量 $v$，有 $v^*Q_2v\ge\lambda_{\min}(W_2)\|W_1^{1/2}v\|^2\ge\lambda_{\min}(W_2)\lambda_{\min}(W_1)$，利用 Rayleigh 商得到相同乘积下界。两个因子的最小特征值分别几乎必然收敛到 $1/4,4/9$，所以 $\liminf_n\lambda_{\min}(Q_{2,n})\ge1/9$。这不是断言真实乘积下边缘等于 $1/9$。

</div>

<div data-mb-solution="ch105-ex05-answer" data-mb-for="ch105-ex05">

取 $q=1-1/\gamma>0$，由 (105.5)，$s(1-u_s)=\gamma u_s(u_s-q)$。又 $u_s\to q$ 且 $u_s>q$，故
$$
\lim_{s\downarrow0}\frac{u_s-q}{s}=\frac{1-q}{\gamma q}=\frac1{\gamma(\gamma-1)}.
$$
积分表示同时给 $(u_s-q)/s=\int_{(0,\infty)}(s+x)^{-1}d\mu_\gamma(x)$。当 $s\downarrow0$，单调收敛知极限就是 $\int_{(0,\infty)}x^{-1}d\mu_\gamma(x)$，这里具体为有限正数。它不包括位于零点的质量，且未对非零部分重新归一化。

</div>

## 第一百零六章

<div data-mb-solution="ch106-ex01-answer" data-mb-for="ch106-ex01">

此时 $F(u)=(1+u)(1+\gamma u)$，故 $Z(u)=u^{-1}+(1+\gamma)+\gamma u$。令 $Z'=-u^{-2}+\gamma=0$，得 $u_*=\gamma^{-1/2}$，$b=(1+\sqrt\gamma)^2$，$Z''(u_*)=2\gamma^{3/2}$。代入 (106.5)，密度主系数为 $1/(\pi b\gamma^{3/4})$。第五章的 MP 密度为 $\sqrt{(b-x)(x-a)}/(2\pi\gamma x)$，其中 $a=(1-\sqrt\gamma)^2$，$b-a=4\sqrt\gamma$，故它除以 $\sqrt{b-x}$ 的极限也是 $\sqrt{b-a}/(2\pi\gamma b)=1/(\pi b\gamma^{3/4})$，完全一致。

</div>

<div data-mb-solution="ch106-ex02-answer" data-mb-for="ch106-ex02">

当 $F=(1+u)^{d+1}$，$u_*=1/d$，每个 $p_j=1/(d+1)$，故 $\sigma^2=d/(d+1)$。矩渐近主系数为 $\sqrt{d+1}/(\sqrt{2\pi}\,d^{3/2})$。由 Stirling 公式，独立计算
$$
\binom{(d+1)k}{k}\sim
\sqrt{\frac{d+1}{2\pi d k}}
\left(\frac{(d+1)^{d+1}}{d^d}\right)^k .
$$
第一百零三章矩公式还除以 $dk+1\sim dk$，所以所得常数为上述值，同时出现 $k^{-3/2}$ 与 $b^k$，核对正确。

</div>

<div data-mb-solution="ch106-ex03-answer" data-mb-for="ch106-ex03">

由 (106.1) 及 $H'(u_*)>0$，实隐函数定理给 $u_*$ 随 $\gamma_i>0$ 可微。由于 $b=Z(u_*,\gamma)$ 且 $Z'_u(u_*,\gamma)=0$，
$$
\frac{\partial b}{\partial\gamma_i}
=\left.\frac{\partial Z}{\partial\gamma_i}\right|_{u=u_*}
=b\frac{u_*}{1+\gamma_i u_*}>0 .
$$
链式求导中含 $\partial u_*/\partial\gamma_i$ 的项由驻点条件精确消去。故右端随任一正长宽比严格增大；在一条连续参数曲线上，导数处处正即推出严格单调。

</div>

<div data-mb-solution="ch106-ex04-answer" data-mb-for="ch106-ex04">

式 (106.1) 成为 $u/(1+u)+4u/(1+2u)=1$，通分即 $4u^2+2u-1=0$，唯一正根为 $u_*=(\sqrt5-1)/4$。由于 $Z(u)=1/u+5+8u+4u^2$，代入并化简得 $b=(11+5\sqrt5)/2$，约为 $11.09$，严格大于 $27/4=6.75$。这也可用习题 106.3 的严格单调性直接比较，而无需比较两个根的近似数值。

</div>

<div data-mb-solution="ch106-ex05-answer" data-mb-for="ch106-ex05">

由于 $b$ 处无原子，且在左邻域测度有连续密度，
$$
\nu([b-h,b])=\int_{b-h}^bf(x)\,dx
=\frac{2}{3\pi b}\sqrt{\frac{2}{Z''(u_*)}}\,h^{3/2}+O(h^2).
$$
误差项来自对 $O(b-x)$ 积分。如果 $b$ 处有正原子，右侧还会有一个与 $h$ 无关的正项，区间质量不会趋零。因此仅证明开区间上的密度主项还不足以得出包含端点的质量公式。

</div>

## 第一百零七章

<div data-mb-solution="ch107-ex01-answer" data-mb-for="ch107-ex01">

$\gamma=1$ 给 $q=0$、$\ell=1$，所以 $r=2,C=1$。由 (107.7)，$f(x)\sim\pi^{-1}x^{-1/2}$。第五章的参数一密度为 $\sqrt{(4-x)x}/(2\pi x)=\sqrt{4-x}/(2\pi\sqrt x)$，其乘以 $\sqrt x$ 后趋于 $1/\pi$，正与公式吻合。零原子没有出现，但连续密度的发散仍可积，故零附近的质量趋零。

</div>

<div data-mb-solution="ch107-ex02-answer" data-mb-for="ch107-ex02">

最大参数为 $\Gamma=4$，故 $q=3/4$，最大参数出现两次给 $r=2$。由 (107.3)，$C=(q/(1-q))4^2(1-2/4)=3\cdot16\cdot1/2=24$。于是连续密度为 $f(x)\sim(\pi\sqrt{24})^{-1}x^{-1/2}$，由 (107.8) 得 $\nu((0,h])\sim2h^{1/2}/(\pi\sqrt{24})$。这不包括质量 $3/4$ 的真正零原子；若区间写作 $[0,h]$，要再加上 $3/4$。

</div>

<div data-mb-solution="ch107-ex03-answer" data-mb-for="ch107-ex03">

虽然 $q$ 仍然是 $3/4$，但最大长宽比四仅出现一次，故 $r=1$，且 $C=3\cdot4(1-3/4)(1-2/4)=3/2$。由 (107.6)，未归一化正谱的第一逆矩是 $2/3$。这次 $q/z$ 之外的柯西变换在零邻域解析、实轴取实值，Stieltjes 反演给出正谱与零的间隙，故不存在连续密度在原点的发散。这与两个参数四并列最大时有实质区别。

</div>

<div data-mb-solution="ch107-ex04-answer" data-mb-for="ch107-ex04">

两个临界值一给 $q=0,r=3,C=1$，故 (107.7) 的密度主项为 $\sqrt3\,x^{-2/3}/(2\pi)$。对 $p\ge0$，负矩有限恰当 $p<1/3$。临界指数 $p=1/3$ 使乘积为 $\sqrt3\,x^{-1}/(2\pi)+O(x^{-2/3})$，误差在原点可积，而远离零的积分有界，所以
$$
\int_{[h,\infty)}x^{-1/3}\,d\nu(x)=\frac{\sqrt3}{2\pi}\log(1/h)+O(1).
$$
这里 $q=0$，故无需从零处另外扣除一个原子，截断纯粹用于处理连续密度的临界发散。

</div>

<div data-mb-solution="ch107-ex05-answer" data-mb-for="ch107-ex05">

全部 $\gamma_j<1$ 时 $q=0,\ell=0,r=1$，$C=\prod_j(1-\gamma_j)>0$，故 $I_1=\prod_j(1-\gamma_j)^{-1}$。单个 $\gamma<1$ 时由第五章 (5.7) 在 $z=0$ 处取极限，$G(0)$ 有限，因为当时正谱支撑与零隔开，于是 $(1-\gamma)G(0)+1=0$，得到 $I_1=-G(0)=1/(1-\gamma)$。该值是归一化逆谱的平均，而非最小特征值的倒数极限。例如 $\gamma=1/4$，定理 55.3 的最小特征值极限为 $1/4$、倒数为四，但 $I_1=4/3$。

</div>

## 第一百零八章

<div data-mb-solution="ch108-ex01-answer" data-mb-for="ch108-ex01">

$\alpha(1-\beta)=1/9$，$\beta(1-\alpha)=4/9$，因此两端为 $x_-=1/9$ 与 $x_+=1$。全空间零原子为 $2/3$，一原子为零；压缩谱零原子为 $(2/3-1/3)/(2/3)=1/2$，一原子仍为零。因为连续谱右端恰好是一，密度在足够接近一点的左侧严格正，且由 (108.5) 呈可积的 $O((1-x)^{-1/2})$ 发散；这与真正的一原子是两种不同的现象。

</div>

<div data-mb-solution="ch108-ex02-answer" data-mb-for="ch108-ex02">

对自由投影 $P,R$，有 $m_1(P)=m_2(P)=\alpha$、$m_1(R)=m_2(R)=\beta$。代入习题 104.3 的二阶乘积矩公式得 $\varphi(PRPR)=\alpha\beta^2+\alpha^2\beta-\alpha^2\beta^2=\alpha\beta(\alpha+\beta-\alpha\beta)$。取所给参数得到 $5/64$，即全空间二阶矩。压缩空间除以 $\beta$ 得二阶矩 $5/32$，均值为 $\alpha=1/4$，故方差为 $5/32-1/16=3/32$。

</div>

<div data-mb-solution="ch108-ex03-answer" data-mb-for="ch108-ex03">

取 $v\in\operatorname{im}R$，$Rv=v$，则 $v^*RPRv=\|Pv\|^2$。因此若 $RPRv=0$，必有 $Pv=0$；反向若 $Pv=0$，显然 $RPRv=0$。若 $RPRv=v$，则 $\|(I-P)v\|^2=\|v\|^2-\|Pv\|^2=0$，得到 $Pv=v$；反向也立即成立。这给出零、一特征空间的精确交集。因 $\dim(U\cap W)\ge(\dim U+\dim W-n)_+$，压缩零根数至少 $(q_n-p_n)_+$，一根数至少 $(p_n+q_n-n)_+$。分别除以 $q_n$，即可得到 (108.5) 的几何下界；自由谱的计算进一步证明极限质量确实等于这些下界。

</div>

<div data-mb-solution="ch108-ex04-answer" data-mb-for="ch108-ex04">

$V^*(I-P)V=I-V^*PV=I-C$，故压缩谱由 $x\mapsto1-x$ 推前。对原子公式，新零原子为 $(\beta-(1-\alpha))_+/\beta=(\alpha+\beta-1)_+/\beta$，新一原子为 $(1-\alpha+\beta-1)_+/\beta=(\beta-\alpha)_+/\beta$。对端点，旧端点之和还可用新参数表达：若 $A=\alpha(1-\beta),B=\beta(1-\alpha)$，旧 $x_\pm=A+B\pm2\sqrt{AB}$；新 $A'=(1-\alpha)(1-\beta),B'=\alpha\beta$，满足 $A'+B'=1-A-B$、$A'B'=AB$，所以新 $x_-=1-x_+$、新 $x_+=1-x_-$。分母 $x(1-x)$ 不变，密度也按反射正确变换。

</div>

<div data-mb-solution="ch108-ex05-answer" data-mb-for="ch108-ex05">

压缩谱无原子，密度为 $(\pi\sqrt{x(1-x)})^{-1}$。令 $x=\sin^2\theta$（$0<\theta<\pi/2$），测度化为 $(2/\pi)d\theta$。积分得总质量一、均值 $(2/\pi)\int_0^{\pi/2}\sin^2\theta\,d\theta=1/2$、二阶矩 $(2/\pi)\int_0^{\pi/2}\sin^4\theta\,d\theta=3/8$（用半角公式）。方差为 $1/8$。全空间还含质量 $1/2$ 的零原子，连续部分只有原压缩质量的一半，故均值 $1/4$、二阶矩 $3/16$，方差 $3/16-1/16=1/8$。本例方差恰好相同，但经验谱测度显然不等。

</div>

## 第一百零九章

<div data-mb-solution="ch109-ex01-answer" data-mb-for="ch109-ex01">

$a=b=1/2$ 给 $\Delta=3/4$，故 $y_\pm=(2\pm\sqrt3)^2$，两端都严格正。由 (109.5)，均值为二、二阶矩为 $1/(1/2)^3+(1/2)/(1/2)^2=8+2=10$，方差为六。分子长宽比 $a<1$，零原子 $(1-1/a)_+=0$，极限谱完全由正谱带中的连续部分组成。

</div>

<div data-mb-solution="ch109-ex02-answer" data-mb-for="ch109-ex02">

此时 $\Delta=2+1/2-1=3/2$，故正谱两端为 $4(1\pm\sqrt{3/2})^2$。$\sqrt{3/2}>1$，故左端 $y_-=4(1-\sqrt{3/2})^2>0$；而零原子为 $1-1/2=1/2$。因此整个极限谱的一半质量是位于零的孤立点，剩余半数连续质量位于严格正的区间，$(0,y_-)$ 内没有任何质量。这与分子临界平方阵 $a=1$ 的无零原子硬边不同。

</div>

<div data-mb-solution="ch109-ex03-answer" data-mb-for="ch109-ex03">

当 $b\downarrow0$，$\Delta\to a$、$y_\pm\to(1\pm\sqrt a)^2$，零原子恒为 $(1-1/a)_+$。对正实 $y$（排除极限带端点），(109.4) 的密度 $f_b(y)$ 逐点趋于
$$
f_0(y)=\frac{\sqrt{((1+\sqrt a)^2-y)(y-(1-\sqrt a)^2)}}{2\pi a y}
\mathbf1_{\{(1-\sqrt a)^2<y<(1+\sqrt a)^2\}} .
$$
这就是第五章的连续 MP 密度。各密度积分均为 $1-(1-1/a)_+$，而第五章 (5.3) 已核对 $f_0$ 的积分也为此值。由 $\min(f_b,f_0)\le f_0$ 及支配收敛有 $\int\min(f_b,f_0)\to\int f_0$，所以 $\int|f_b-f_0|\to0$。加上恒定零原子，得到弱收敛，实际上更强的总变差收敛。支撑右端也有统一紧界，故各固定非负阶矩收敛。

</div>

<div data-mb-solution="ch109-ex04-answer" data-mb-for="ch109-ex04">

最终 $A_n,B_n$ 都正定，故 $F_n^{-1}=B_n^{1/2}A_n^{-1}B_n^{1/2}=M_nM_n^*$，其中 $M_n=B_n^{1/2}A_n^{-1/2}$。交换分子与分母得到 $A_n^{-1/2}B_n A_n^{-1/2}=M_n^*M_n$。这两者的谱均为 $M_n$ 的奇异值平方，相同。由定理 55.3，$\lambda_{\min}(A_n)$ 最终远离零，且 $\|B_n\|$ 最终有界，故 $\lambda_{\min}(F_n)\ge\lambda_{\min}(A_n)/\|B_n\|$ 最终有严格正的确定下界。由弱收敛可对 $1/y$ 取积分，所得极限就是交换参数 Fisher 矩阵的均值；根据 (109.5)，它等于 $1/(1-a)$。

</div>

<div data-mb-solution="ch109-ex05-answer" data-mb-for="ch109-ex05">

$b\uparrow1$ 时 $\Delta=a+b-ab\to1$，于是 $(1-b)^2y_+=(1+\sqrt\Delta)^2\to4$，即 $y_+\sim4(1-b)^{-2}$。均值恰为 $(1-b)^{-1}$，方差 $\Delta/(1-b)^3\sim(1-b)^{-3}$。因此三个发散阶数分别为一、三、二（均值、方差、右端）。定理假定固定极限长宽比 $b<1$，用到分母最小特征值严格远离零的结论；这些公式没有控制随 $n$ 同时变化且趋向一的分母参数，不能未经一致估计就交换两个极限。

</div>

## 第一百一十章

<div data-mb-solution="ch110-ex01-answer" data-mb-for="ch110-ex01">

中心化后的原谱自由累积量为 $\kappa_1=0,\kappa_2=\sigma^2,\kappa_3=c_3,\kappa_4=c_4-2\sigma^4$。压缩后的中心化不会影响二阶以上累积量，且 (110.2) 使这些累积量分别乘 $t,t^2,t^3$。利用第一百章中心化时的矩公式，压缩中心二、三、四阶矩依次为
$$
t\sigma^2,\qquad
t^2c_3,\qquad
t^3(c_4-2\sigma^4)+2t^2\sigma^4.
$$
其中四阶存在两个二阶块的非交叉分拆，故不能仅将原四阶矩乘 $t^3$。

</div>

<div data-mb-solution="ch110-ex02-answer" data-mb-for="ch110-ex02">

原谱中心化且二、四阶矩均为一，故二阶自由累积量为一，四阶为 $1-2=-1$。压缩后二阶矩为 $t$，四阶矩为 $-t^3+2t^2$。放大 $1/\sqrt t$ 后二阶矩为一、四阶矩为 $2-t\to2$，与标准半圆律的四阶矩一致。原谱只有两个原子，与半圆密度十分不同，这反映出薄压缩的普适性。

</div>

<div data-mb-solution="ch110-ex03-answer" data-mb-for="ch110-ex03">

由 (110.2) 压缩 MP 参数为 $t\gamma$。取 $t=1/2$ 得参数 $3/2$，故零原子为 $1-2/3=1/3$，均值一、方差 $3/2$，右端 $(1+\sqrt{3/2})^2$。取 $t=1/4$ 得参数 $3/4$，零原子为零，均值一、方差 $3/4$，右端 $(1+\sqrt3/2)^2$。两次压缩比例不同导致正谱形状与零点质量不同，但都保持原谱均值。

</div>

<div data-mb-solution="ch110-ex04-answer" data-mb-for="ch110-ex04">

若原谱第六阶自由累积量为 $\kappa_6$，两次压缩后的第六阶为 $(1/3)^5(1/2)^5\kappa_6=(1/6)^5\kappa_6$，正是一次压缩同一比例的结果。实际上每阶累积量皆有此乘法性，定理 110.3 由此推出谱律半群性。这个等式需要每一次压缩谱极限满足自由性。有限维确定投影可能选择不同特征向量子空间，例如同一对角矩阵保留最小或最大特征值方向，其压缩谱即使维数完全相同也可以截然不同。

</div>

<div data-mb-solution="ch110-ex05-answer" data-mb-for="ch110-ex05">

$\rho_t$ 的前三个累积量为 $0,1,\sqrt t\,c$，中心化情形第三矩等于第三累积量，故其三阶矩是 $c\sqrt t$，而标准半圆律三阶矩为零。这给出三阶矩偏差的精确 $\sqrt t$ 标度；即使某个单独的多项式矩知道其偏差量级，也不能控制所有可测集合上的概率偏差。总变差需要更全面的密度或概率比较，而薄压缩定理的证明只建立弱收敛及固定阶矩收敛。

</div>

## 第一百一十一章

<div data-mb-solution="ch111-ex01-answer" data-mb-for="ch111-ex01">

$G_\mu(\omega)=1/(\omega-a)$，固定点成为 $\omega=z+(1-t)(\omega-a)$，解得 $\omega=(z-(1-t)a)/t$，其虚部为 $\operatorname{Im}z/t>0$。因此 $G_\nu(z)=G_\mu(\omega)/t=1/(z-a)$，恢复 $\nu=\delta_a$。原子公式也给 $(1+t-1)_+/t=1$。具体到矩阵，标量倍单位阵压缩后仍是相同标量倍新单位阵。

</div>

<div data-mb-solution="ch111-ex02-answer" data-mb-for="ch111-ex02">

用 Cauchy–Schwarz 对函数 $(\omega-x)^{-1}$ 与常数函数一取积分，因 $\mu$ 为概率测度，
$$
|G_\mu(\omega)|^2\le\int|\omega-x|^{-2}d\mu(x).
$$
所以所给比值至少一。记 $\eta'=\operatorname{Im}\omega,\eta=\operatorname{Im}z$，式 (111.4) 于是给 $1-\eta/\eta'\ge1-t$，即 $\eta'\ge\eta/t$。点质量时上式可以取等号，如习题 111.1；对于非点质量，则该 Cauchy–Schwarz 严格不等，因为预解式函数不可能在两个不同实点同时取同一值。

</div>

<div data-mb-solution="ch111-ex03-answer" data-mb-for="ch111-ex03">

$t=4/5$ 时阈值为 $1/5$，三个原子的剩余归一化质量分别为 $(1/2-1/5)/(4/5)=3/8$、$(3/10-1/5)/(4/5)=1/8$、$(1/5-1/5)_+/(4/5)=0$。当 $t=1/2$，阈值等于 $1/2$，三个原始质量都不严格超过该阈值，所以全部消失。在其他任何点 $a$，原始原子质量为零，由 (111.5) 也不能产生新原子。因此前一种压缩有总原子质量 $1/2$，后一种压缩完全无原子；无原子本身并不推出密度处处存在。

</div>

<div data-mb-solution="ch111-ex04-answer" data-mb-for="ch111-ex04">

第一次压缩原子质量为 $p_t=(p+t-1)_+/t$，第二次为 $(p_t+s-1)_+/s$。若 $p+t-1\le0$，则 $p_t=0$，第二次仍为零，且 $p+st-1\le p+t-1\le0$。若 $p+t-1>0$，代入得
$$
\frac{(p_t+s-1)_+}{s}
=\frac{(p+t-1+t(s-1))_+}{st}
=\frac{(p+st-1)_+}{st}.
$$
故两次压缩与一次比例 $st$ 的原子规则完全一致，这也是自由累积量半群性的一个独立核对。

</div>

<div data-mb-solution="ch111-ex05-answer" data-mb-for="ch111-ex05">

在 $z=i$ 时二次方程变为 $\omega^2+(1-2i)\omega+i=0$，判别式为 $-3-8i$。令 $A=\sqrt{(\sqrt{73}-3)/2}$、$B=\sqrt{(\sqrt{73}+3)/2}$，则 $A,B>0$，$A^2-B^2=-3$、$2AB=8$，平方根之一为 $A-iB$。两根为 $(-1+2i\pm(A-iB))/2$。因 $B>2$，取加号的虚部为 $(2-B)/2<0$；取减号的根 $\omega=(-1-A+i(2+B))/2$ 位于上半平面，且是唯一的正确根。由 (111.1) 与 $t=1/2$，$G_\nu(i)=1/(\omega-i)=2/(-1-A+iB)$，其虚部确实严格负。

</div>

## 第一百一十二章

<div data-mb-solution="ch112-ex01-answer" data-mb-for="ch112-ex01">

三阶不交叉分拆按块数分为一块、三个两块分拆、一个三块分拆。因此
$$
m_3(\nu)=h_3+3\gamma h_1h_2+\gamma^2h_1^3.
$$
由伴随迹关系 $m_k(\underline\nu)=\gamma m_k(\nu)$，得到 $m_2(\underline\nu)=\gamma h_2+\gamma^2 h_1^2$ 及 $m_3(\underline\nu)=\gamma h_3+3\gamma^2h_1h_2+\gamma^3h_1^3$。这也可直接使用伴随自由累积量 $\kappa_j=\gamma h_j$ 代入前三阶矩公式获得。

</div>

<div data-mb-solution="ch112-ex02-answer" data-mb-for="ch112-ex02">

代入 $H=\delta_1$，有 $z=1/g+\gamma/(1-g)$，即 $zg^2-(z+1-\gamma)g+1=0$。令 $G=G_\nu(z)$，代入 $g=(1-\gamma)/z+\gamma G$ 展开，$z^{-1}$ 级别的两项恰好相消；剩余为 $\gamma^2 zG^2-\gamma(z+\gamma-1)G+\gamma=0$。除以非零 $\gamma$ 得
$$
\gamma zG^2-(z+\gamma-1)G+1=0,
$$
恰为 (5.7)。正确根由无穷远归一化与对应的伴随变换虚部符号确定，不能取另一二次根。

</div>

<div data-mb-solution="ch112-ex03-answer" data-mb-for="ch112-ex03">

$r=2/3$、$b=2$，有效比例 $r\gamma=4/3$。由 (112.6) 或降维例子，样本谱零原子为 $\max(1/3,1-1/2)=1/2$；伴随谱零原子为 $(1-2(2/3))_+=0$。由 $2/3$ 权重的缩放 MP 部分产生正谱，其端点为 $2(1\pm\sqrt{4/3})^2$，其中左端严格正。样本零原子的来源包括零总体坐标及非零总体部分在高变量低样本时的秩限制，两部分不能各自按未降维长宽比统计再简单相加。

</div>

<div data-mb-solution="ch112-ex04-answer" data-mb-for="ch112-ex04">

这里 $z=-1/v+1/[4(1+v)]+1/(1+4v)$。乘以 $4v(1+v)(1+4v)$，右边化为 $-4-15v-8v^2$，移项得
$$
16z v^3+(20z+8)v^2+(4z+15)v+4=0 .
$$
若 $z$ 位于上半平面，真正的伴随 Stieltjes 变换 $v$ 必须满足 $\operatorname{Im}v>0$，从定理 112.2 知满足原有理方程的该类根唯一。清分母时要求 $v\ne0,-1,-1/4$；这些值即原方程的极点，不能作为解。

</div>

<div data-mb-solution="ch112-ex05-answer" data-mb-for="ch112-ex05">

对任意 $k\ge1$，$m_k(\nu_\gamma)=\sum_\pi\gamma^{|\pi|-1}\prod_{B\in\pi}h_{|B|}$。当 $\gamma\downarrow0$，只有全块分拆贡献 $h_k$，余项趋零。若总体谱支撑于 $[0,M]$，则 $h_j\le M^j$，当 $0<\gamma\le1$ 有 $m_k(\nu_\gamma)\le C_k M^k\le(4M)^k$，其中 $C_k$ 是不交叉分拆的 Catalan 数。由任意阶矩上界可知所有这些非负测度都支撑在 $[0,4M]$（区间外正质量将违反高阶矩上界），故矩收敛与多项式稠密性推出弱收敛到 $H$。若 $M=0$ 则均为零点质量。伴随谱所有正阶矩为 $\gamma$ 倍样本谱矩，反而趋零，其极限为 $\delta_0$。这正是冗余样本空间的强制零方向占主导的结果。

</div>

## 第一百一十三章

<div data-mb-solution="ch113-ex01-answer" data-mb-for="ch113-ex01">

$Z(v)=-1/v+(1/4)/(1+v)$，故 $Z'=v^{-2}-1/[4(1+v)^2]$。令导数为零等价于 $1+v=\pm v/2$，给出根 $v=-2,-2/3$，都不是极点零、负一。分别代入得到 $Z(-2)=1/2-1/4=1/4$，$Z(-2/3)=3/2+3/4=9/4$。这正好是 $(1\pm1/2)^2$，即第五章 MP 参数 $1/4$ 的左右谱端。

</div>

<div data-mb-solution="ch113-ex02-answer" data-mb-for="ch113-ex02">

$v_0=-1/2$ 时，$Z=2+\frac1{10}(\frac12/(1/2)+\frac12\cdot 4/(-1))=19/10$。而 $Z'=4-\frac1{10}[\frac12/(1/2)^2+\frac12\cdot16/(-1)^2]=4-1=3>0$。$v_0$ 不等于极点零、负一、负四分之一，故按定理 113.1，$x=19/10$ 严格处于样本谱支撑之外，并存在包含它的开空隙。单靠此计算仅保证这个空隙，并未计算所有谱带端点。

</div>

<div data-mb-solution="ch113-ex03-answer" data-mb-for="ch113-ex03">

右端对应 $v_*=-2/3$。$Z''(v)=-2/v^3+(1/2)/(1+v)^3$，代入得 $Z''(v_*)=27/4+27/2=81/4$，故 $D=81/8>0$。由 (113.3) 密度的主系数为 $1/[\pi(1/4)\sqrt{81/8}]=8\sqrt2/(9\pi)$。另一方面 MP 密度 $\sqrt{(b-x)(x-a)}/(2\pi\gamma x)$ 的对应系数是 $\sqrt{b-a}/(2\pi\gamma b)$，代入 $b=9/4,a=1/4,\gamma=1/4$ 得相同值。

</div>

<div data-mb-solution="ch113-ex04-answer" data-mb-for="ch113-ex04">

$v_*=-1/2$ 给 $r_1=-1$、$r_2=2$，前两阶驻点条件为 $\gamma(4-3w)=1$、$\gamma(8-9w)=1$。两式相减并用 $\gamma>0$，得 $6w-4=0$，所以 $w=2/3$，再代回得 $\gamma=1/2$。它们分别在所需权重和参数范围内，故解唯一。$Z(v_*)=2+\frac12(\frac23/(1/2)+\frac13\cdot4/(-1))=2$，即尖点正好位于二。

</div>

<div data-mb-solution="ch113-ex05-answer" data-mb-for="ch113-ex05">

记 $A=\sqrt3/(2\pi\gamma c^{1/3})>0$。定理 113.4 已排除 $x_*$ 处原子，且左右均有连续密度主项 $A|x-x_*|^{1/3}$。积分得到
$$
\nu([x_*-h,x_*+h])=\frac32 A h^{4/3}+O(h^{5/3}).
$$
而常规平方根端点仅在一侧有谱，密度主项为 $B\sqrt{|x-x_*|}$，所以该侧长为 $h$ 的区间质量主项为 $(2/3)Bh^{3/2}$。因为 $4/3<3/2$，相同小邻域尺度下，尖点两侧累计谱质量的幂次衰减更慢。不过这些幂次只描述整体谱质量，不能直接推出相应局部点过程的分布。

</div>

## 第一百一十四章

<div data-mb-solution="ch114-ex01-answer" data-mb-for="ch114-ex01">

对角中心化项为 $\sum_i A_{ii}(\xi_i^2-1)$，其方差是 $(\mu_4-1)\sum_i A_{ii}^2$。非对角部分因 $A$ 对称，可写作 $2\sum_{i<j}A_{ij}\xi_i\xi_j$，不同无序对的交叉项至少有一个指标仅出现一次，期待为零，故其方差为 $4\sum_{i<j}A_{ij}^2=2\sum_{i\ne j}A_{ij}^2$。两部分的协方差也为零，因为对角项与一个非对角对相乘至少有一个独立中心化条目只出现一次。因此总方差为
$$
(\mu_4-1)\sum_i A_{ii}^2+2\sum_{i\ne j}A_{ij}^2 .
$$
这说明 (114.1) 的普适上界在常见实对称情形可以进一步精确计算。

</div>

<div data-mb-solution="ch114-ex02-answer" data-mb-for="ch114-ex02">

秩一预解式公式给减量 $q_2/(1+q_1)$，其中 $q_i=w^*R_0^i w\ge0$。由于 $R_0^2\preceq s^{-1}R_0$，有 $q_2\le q_1/s$，故 $0\le q_2/(1+q_1)\le s^{-1}q_1/(1+q_1)\le1/s$。换列时两个矩阵可先去除相应列，二者对共同背景的减量分别落在同一实区间 $[0,1/s]$，两减量之差的绝对值至多该区间长度 $1/s$，而不是简单加总两个减量上界 $2/s$。

</div>

<div data-mb-solution="ch114-ex03-answer" data-mb-for="ch114-ex03">

因 $p/n\to1/2$，最终 $p\ge n/3$，取 $s=2$ 时 (114.5) 给
$$
\mathbb P(|F_n-\mathbb EF_n|>\varepsilon)\le
2\exp(-8\varepsilon^2p^2/n)\le2\exp(-8\varepsilon^2n/9).
$$
右边是可求和的几何衰减，故第一 Borel–Cantelli 引理说明任何固定偏离阈值最终几乎必然不再发生。该引理只需要各事件概率之和有限，不要求事件彼此独立，所以即使不同 $n$ 之间共享某些随机变量，也可以得出该结论。

</div>

<div data-mb-solution="ch114-ex04-answer" data-mb-for="ch114-ex04">

Rademacher 条目独立、均值零、二阶绝对矩为一、四阶绝对矩为一，因此定理 114.4 的条件完全满足。它的弱谱极限就是同样总体谱和长宽比的高斯样本谱。由 (112.6)，$q_0=1/2,\gamma=3$，样本零原子为 $\max(1/2,1-1/3)=2/3$，伴随零原子为 $(1-3(1-1/2))_+=0$。这是整体极限谱的原子质量，定理不宣称每张 Rademacher 样本在有限维精确达到最大可能秩。

</div>

<div data-mb-solution="ch114-ex05-answer" data-mb-for="ch114-ex05">

取 $\lambda_n=(1-1/n)\delta_1+(1/n)\delta_n$。对任意 $s>0$，
$$
\int\frac{1}{x+s}d\lambda_n(x)=\frac{1-1/n}{1+s}+\frac1{n(n+s)}
\longrightarrow\frac1{1+s},
$$
等于 $\delta_1$ 的相应负轴变换。但是二阶矩为 $1-1/n+n$，趋于无穷而不是一。虽然逃至大特征值的质量趋零、整体谱弱收敛仍成立，却可由这些离群特征值主导大阶矩；这就是整体谱普适性不自动给出未有界矩测试的理由。

</div>

## 第一百一十五章

<div data-mb-solution="ch115-ex01-answer" data-mb-for="ch115-ex01">

代入 $f\equiv1$ 得 $m_\nu(-s)=1/[s(1+a v_s)]$（此处 $m$ 取 Stieltjes 正符号）。由 (115.5)，$1-sv_s=\gamma av_s/(1+av_s)$，所以
$$
sv_s=1-\gamma+\frac{\gamma}{1+av_s},
\qquad
v_s=\frac{1-\gamma}{s}+\gamma m_\nu(-s).
$$
这恰是将 (112.2) 对 $1/(x+s)$ 作积分后的关系。若总体常数 $a>0$，加权迹矩阵也只是普通预解式乘以 $a$，与总体无方向差异这一事实相符。

</div>

<div data-mb-solution="ch115-ex02-answer" data-mb-for="ch115-ex02">

式 (115.5) 化为 $1-v=v/(1+2v)$。乘以 $1+2v$ 得 $1-2v^2=0$，唯一正根 $v_s=1/\sqrt2$，位于 $(0,1]$。对 $f(x)=x$ 用 (115.4)，得到加权迹 $\frac12\cdot2/(1+2/\sqrt2)=1/(1+\sqrt2)=\sqrt2-1$。普通迹则为 $\frac12+\frac1{2(1+\sqrt2)}=1/\sqrt2$。因 $\gamma=1$，样本与伴随极限测度相同，后一结果恰好等于 $v_s$。

</div>

<div data-mb-solution="ch115-ex03-answer" data-mb-for="ch115-ex03">

取 (112.5) 的虚部，利用 $z=x+i0$ 和 $y>0$，
$$
0=\frac{y}{|v|^2}-\gamma y\sum_j\frac{w_j a_j^2}{|1+a_jv|^2},
$$
从而 $1/|v|^2=\gamma\sum_j w_j a_j^2/|1+a_jv|^2$。再取实部，
$$
x=-\frac{u}{|v|^2}
+\gamma\sum_j\frac{w_j a_j(1+a_ju)}{|1+a_jv|^2}.
$$
将前一个等式代入，所有含 $u$ 的项恰好抵消，得到 $x=\gamma\sum_j w_j a_j/|1+a_jv|^2$。把各份额的 (115.7) 相加，正是此等式的右边除以 $x$，故为一。

</div>

<div data-mb-solution="ch115-ex04-answer" data-mb-for="ch115-ex04">

当 $v=i/2$，两个组在共同因子 $\gamma/x$ 之外的份额分别为 $(1/2)/(1+1/4)=2/5$ 与 $(3/2)/(1+9/4)=6/13$。它们的相对比为 $(2/5):(6/13)=13:15$，因而归一化份额为 $13/28,15/28$。这里共同因子在取比时抵消，不需要知道 $\gamma$ 的具体数值（但给定边界值能否在某个参数模型中出现，仍受从属方程约束）。

</div>

<div data-mb-solution="ch115-ex05-answer" data-mb-for="ch115-ex05">

若重特征值 $\lambda$ 的特征空间投影为 $Q_\lambda$，在该空间任取规范正交基 $\{u_i\}$，都有 $Q_\lambda=\sum_i u_i u_i^*$，于是
$$
\sum_{\lambda_i=\lambda}\langle u_i,P_{j,p}u_i\rangle
=\operatorname{Tr}(P_{j,p}Q_\lambda),
$$
此值仅依赖两个投影，与基的选择无关。整个加权测度每个原子处的总权重因而定义良好。公式 (115.7) 由归一化加权迹的弱极限获得，只确定在谱区间内累积的组投影质量；局部单个特征向量的极限涉及更细的随机信息，归一化迹对任何有限数量的特征向量变化都不敏感，因此不能仅凭该公式证明单向量极限。

</div>

## 第一百一十六章

<div data-mb-solution="ch116-ex01-answer" data-mb-for="ch116-ex01">

由 $R_\lambda=(c+\lambda)^{-1}I$，条件风险 (116.2) 变为
$$
\mathcal E_n(\lambda)=m\frac{\tau^2\lambda^2+\sigma^2\gamma_n c}{(c+\lambda)^2}.
$$
求导得到 $\mathcal E_n'(\lambda)=2mc(\tau^2\lambda-\sigma^2\gamma_n)/(c+\lambda)^3$。当 $\tau^2,\sigma^2$ 均为正数时，导数在 $\lambda_{*,n}=\sigma^2\gamma_n/\tau^2$ 下方为负，在上方为正，故这是唯一最小点。若训练噪声为零而参数方差正，则风险随 $\lambda>0$ 增大而增大，其下确界在 $\lambda\downarrow0$；若参数方差为零而噪声正，则风险随 $\lambda$ 增大而减小，其下确界在 $\lambda\to\infty$。两者均零时风险恒零。

</div>

<div data-mb-solution="ch116-ex02-answer" data-mb-for="ch116-ex02">

代入 $H=\delta_a$ 得 $h(v)=a/(1+av)$、$J(v)=a/(1+av)^2$、$K(v)=a^2/(1+av)^2$。伴随方程变为 $1-sv_s=\gamma av_s/(1+av_s)$，乘以 $1+av_s$ 并移项得到
$$
sa v_s^2+[s+(\gamma-1)a]v_s-1=0.
$$
因为 $sa>0$、常数项为负，两根符号相反，故唯一正解为 $[-(s+(\gamma-1)a)+\sqrt{(s+(\gamma-1)a)^2+4sa}]/(2sa)$。将它与上述三个有理式代入 (116.6) 即得任意正岭参数的风险，无需计算谱密度。

</div>

<div data-mb-solution="ch116-ex03-answer" data-mb-for="ch116-ex03">

若总体不是退化的零点谱，(116.7) 给 $\lambda_*=3\cdot1/2=3/2$。由 (116.8)，在 $\lambda=1/2$ 处 $\tau^2\lambda-\sigma^2\gamma=1-3=-2<0$，故风险严格递减；在 $\lambda=2$ 处该差为 $4-3=1>0$，故风险严格递增。若 $H=\delta_0$，测试协方差在整体平均尺度上退化，极限风险恒零，不再有唯一最优正则参数。

</div>

<div data-mb-solution="ch116-ex04-answer" data-mb-for="ch116-ex04">

在 $\lambda_*=\gamma\sigma^2/\tau^2$ 时，$\sigma^2\gamma=\tau^2\lambda_*$，积分分子为 $\tau^2\lambda_*^2+\tau^2\lambda_* x=\tau^2\lambda_*(x+\lambda_*)$。一次约分得到
$$
\mathcal E(\lambda_*)=\tau^2\lambda_*\int\frac{d\omega(x)}{x+\lambda_*}
=\sigma^2\gamma T(\lambda_*).
$$
若测试响应还包含独立中心化噪声且方差为 $\sigma^2$，则总风险在这一步再加上 $\sigma^2$，因该测试噪声与估计误差的交叉项为零。这不会改变使预测超额风险最小的正则参数。

</div>

<div data-mb-solution="ch116-ex05-answer" data-mb-for="ch116-ex05">

偏差的被积函数为 $\tau^2\lambda^2/(x+\lambda)^2$，对每个非负 $x$ 趋于 $\tau^2$，且由 $\tau^2$ 控制。因为 $\omega$ 是总质量 $h_1$ 的有限非负测度，支配收敛给偏差趋于 $\tau^2 h_1$。另一方面 $x/(x+\lambda)^2\le1/(4\lambda)$，由 $(x-\lambda)^2\ge0$ 即可验证，故训练噪声方差不超过 $\sigma^2\gamma h_1/(4\lambda)\to0$。总风险趋于 $\tau^2 h_1$，与强正则化将估计量压向零、只剩未知参数本身的预测误差相符。

</div>

## 第一百一十七章

<div data-mb-solution="ch117-ex01-answer" data-mb-for="ch117-ex01">

由 $\gamma av_0/(1+av_0)=1$ 解得 $v_0=1/[a(\gamma-1)]$。且 $K(v_0)/J(v_0)=a$，故 (117.4) 中偏差为 $\tau^2 a(1-1/\gamma)$，方差为 $\sigma^2/(\gamma-1)$。统一总体尺度 $a$ 增大会按同一倍率放大未识别参数方向的预测偏差，但在趋零正则的极限中噪声方差不变，因为样本设计尺度与测试协方差尺度的作用相互抵消。

</div>

<div data-mb-solution="ch117-ex02-answer" data-mb-for="ch117-ex02">

$\gamma=2$ 时的根方程为 $v_0/(1+v_0)+4v_0/(1+4v_0)=1$。通分后 $4v_0^2=1$，故唯一正根 $v_0=1/2$。总体加权零质量为 $1/(\gamma v_0)=1$，尽管未加权样本谱的零质量为 $1-1/\gamma=1/2$。又
$$
J(v_0)=\tfrac12\frac{1}{(3/2)^2}+\tfrac12\frac{4}{3^2}=\frac49,\qquad
K(v_0)=\tfrac12\frac{1}{(3/2)^2}+\tfrac12\frac{16}{3^2}=\frac{10}9 .
$$
因此训练噪声风险趋于 $\sigma^2 v_0K/J=5\sigma^2/4$，偏差趋于 $\tau^2$，两者相加即为总超额风险极限。

</div>

<div data-mb-solution="ch117-ex03-answer" data-mb-for="ch117-ex03">

此总体的第一逆矩是 $m_{-1}=\frac12+\frac18=5/8$。由 (117.6)，
$$
V(s)=\sigma^2\sqrt{\frac25}\,s^{-1/2}+o(s^{-1/2}),\qquad
B(s)=\tau^2\sqrt{\frac25}\,s^{1/2}+o(s^{1/2}).
$$
故训练噪声方差非零时风险按 $s^{-1/2}$ 发散；其系数相比白总体的 $\sigma^2/2$ 发生变化。偏差项仍然趋零，不能抵消噪声发散。

</div>

<div data-mb-solution="ch117-ex04-answer" data-mb-for="ch117-ex04">

这里 $\tau^2=4,\sigma^2=1$，故 $\gamma>1$ 时的曲线为 $4(1-1/\gamma)+1/(\gamma-1)$。由 $\tau>\sigma$，唯一驻点 $\gamma_*=\tau/(\tau-\sigma)=2$。在该处风险为 $4(1-1/2)+1/(2-1)=3$，它是过参数化区域的最小值，因为导数在其左侧负、右侧正。$\gamma\to\infty$ 时风险趋于四，所以该模型的第二次下降之后还有一段逐步回升，不是严格递减到无穷宽度。

</div>

<div data-mb-solution="ch117-ex05-answer" data-mb-for="ch117-ex05">

取 $\sigma^2=0$，欠参数化时 (117.3) 给风险极限为零；临界时 (117.6) 中偏差为 $\tau^2\sqrt{s}/2+o(\sqrt s)$，仍趋于零；过参数化时 (117.4) 的方差项为零而偏差为 $\tau^2(1-1/\gamma)$。因此此模型临界发散完全来自训练噪声经近零样本特征值的放大；无训练噪声时，即便存在硬边，也不必有平均超额预测风险的无穷峰值。若有不可约测试噪声，应在相应预测总风险另外加入其方差。

</div>

## 第一百一十八章

<div data-mb-solution="ch118-ex01-answer" data-mb-for="ch118-ex01">

给定样本基下总体对角元为二和三，所以由 (118.1) 最优估计为 $\operatorname{diag}(2,3)$，平方 Frobenius 误差仅剩两个绝对值为一的非对角条目，总平方误差为二，除以维数二得到归一化损失一。如果取消保持样本特征向量的约束，直接估计为给定的真实总体矩阵，损失为零；这说明样本基内的最优性与任意矩阵类中的最优性不同。在实际任务中真实矩阵未知，后者只是另一项理想基准的比较。

</div>

<div data-mb-solution="ch118-ex02-answer" data-mb-for="ch118-ex02">

由 (115.7)，当 $H=w\delta_a+(1-w)\delta_b$ 且 $a,b>0$，$d_\Sigma(x)=a\pi_a(x)+b\pi_b(x)$，其中 $\pi_i=\gamma w_i a_i/[x|1+a_i v|^2]$ 是各总体组的相对份额。习题 115.3 已核对 $\pi_a+\pi_b=1$ 且两者非负，所以校正值落在 $a,b$ 构成的闭区间。若 $0<w<1$、$a\ne b$ 且当前正谱位置满足定理的严格正虚部条件，两份额都严格正，从而校正值严格位于两端之间。

</div>

<div data-mb-solution="ch118-ex03-answer" data-mb-for="ch118-ex03">

习题 115.4 给出两个总体方向的相对份额为 $13/28$ 与 $15/28$，从而最优协方差校正值为
$$
d_\Sigma=1\cdot\frac{13}{28}+3\cdot\frac{15}{28}
=\frac{58}{28}=\frac{29}{14}.
$$
因此它严格位于一与三之间。这不是简单的总体均值二，因为该样本谱位置对两个总体方向的平均投影份额并不相同。

</div>

<div data-mb-solution="ch118-ex04-answer" data-mb-for="ch118-ex04">

样本一、二阶矩为 $m_1(\nu)=h_1$、$m_2(\nu)=h_2+\gamma h_1^2$。由定理 118.3 证明中的 $m_\omega(z)=-z^{-1}\int a/(1+a v(z))dH(a)$，利用 $v(z)=-1/z+O(z^{-2})$，展开为 $-h_1/z-h_2/z^2+O(z^{-3})$。因此 $\int d_\Sigma\,d\nu=h_1$，$\int x d_\Sigma(x)d\nu(x)=\int x\,d\omega=h_2$。最小化 $L^2(\nu)$ 中的 $\int(u+cx-d_\Sigma(x))^2d\nu$，两个正规方程为
$u+ch_1=h_1$、$uh_1+c(h_2+\gamma h_1^2)=h_2$。由于 $h_1>0$ 和 $\gamma>0$ 保证样本方差严格正，方程唯一解为
$$
c=\frac{h_2-h_1^2}{h_2-h_1^2+\gamma h_1^2},\qquad
u=(1-c)h_1.
$$
极限样本谱紧支撑，所以可在支撑外将该仿射函数延拓为有界连续函数而不改变泛函损失。

</div>

<div data-mb-solution="ch118-ex05-answer" data-mb-for="ch118-ex05">

常数类最小于 $f=h_1$，其损失为 $h_2-h_1^2$。非线性泛函最优损失为 $h_2-\int d_\Sigma^2d\nu$，所以常数损失减去非线性损失等于 $\int d_\Sigma^2d\nu-h_1^2=\operatorname{Var}_\nu(d_\Sigma)\ge0$。若 $H=\delta_a$，加权测度为 $a\nu$，故 $d_\Sigma=a$ 恒定，两者损失相同。样本谱可以按 MP 律具有宽连续谱带，但这种分散源于高维有限样本噪声，并不表示总体方向的方差真的不同。

</div>

## 第一百一十九章

<div data-mb-solution="ch119-ex01-answer" data-mb-for="ch119-ex01">

由于 $P_x$ 与 $H$ 等价且 $H=\delta_a$，有 $P_x=\delta_a$，故 $d_{\mathrm{prec}}(x)=\int a^{-1}dP_x=a^{-1}$，协方差校正同样为 $a$。若 $\gamma>1$，$v_0=1/[a(\gamma-1)]$，$h_{-1}=1/a$，故零方向精度值由 (119.7) 为
$$
\frac{\gamma}{a(\gamma-1)}-\frac1{a(\gamma-1)}=\frac1a .
$$
协方差零方向校正 (119.6) 也是 $a$。在整个样本谱上两个最优校正互为倒数，因为所有方向的总体方差完全一样。

</div>

<div data-mb-solution="ch119-ex02-answer" data-mb-for="ch119-ex02">

由 $q_0=1/3,\gamma=2$，样本零原子质量 $q=\max(1/3,1/2)=1/2$，且 $\gamma r=2\cdot2/3=4/3>1$。正根方程 $\gamma\int av_0/(1+a v_0)dH=1$ 化为 $(8/3)v_0/(1+2v_0)=1$，给 $v_0=3/2$。因此加权零原子质量为 $1/(\gamma v_0)=1/3$，除以 $q$ 得 $d_\Sigma(0)=2/3$。零样本方向虽然还包含真正的零总体空间，但因为样本数不足以覆盖整体有效正方向，仍必须给该零谱组分配正的协方差值。

</div>

<div data-mb-solution="ch119-ex03-answer" data-mb-for="ch119-ex03">

习题 117.2 得 $v_0=1/2$，而 $q=1-1/2=1/2$、$h_{-1}=\frac12+\frac18=5/8$。因此 (119.6) 给 $d_\Sigma(0)=1/[(2-1)/2]=2$；(119.7) 给 $d_{\mathrm{prec}}(0)=(5/8)/(1/2)-1/2=3/4$。协方差值的倒数是 $1/2$，明显小于最优精度值 $3/4$，二者乘积为 $3/2$。这是对样本零方向的总体方差平均再倒数与相反顺序计算的差别。

</div>

<div data-mb-solution="ch119-ex04-answer" data-mb-for="ch119-ex04">

第一个总体方向特征值为一、份额 $13/28$；第二个为三、份额 $15/28$。精度校正为 $d_{\mathrm{prec}}=13/28+(15/28)(1/3)=18/28=9/14$。习题 118.3 得协方差校正 $29/14$，乘积为 $261/196>1$。两个不同的正总体方向对该样本谱位置都有严格正的份额，所以 Cauchy–Schwarz 不等式严格；直接将协方差校正值取倒数 $14/29$ 无法达到精度损失的最优校正。

</div>

<div data-mb-solution="ch119-ex05-answer" data-mb-for="ch119-ex05">

总体有效正比例 $r=1/4$，所以 $\gamma r=3/4<1$，而样本零原子为 $\max(3/4,1-1/3)=3/4$。伴随参数 $v_s\to\infty$，故加权零原子 $\lim h(v_s)=0$，除以非零 $q=3/4$ 得最优协方差校正为零。若总体有严格正下界而同样 $\gamma=3$，则有效比例为一，$\gamma r=3>1$，样本零原子为 $2/3$，伴随参数趋于严格正有限根 $v_0$，零方向协方差校正 $1/(2v_0)>0$。前者零空间由总体真正退化方向产生，后者还缺少观测正总体方向的样本，故两者不能同样处理。

</div>

## 第一百二十章

<div data-mb-solution="ch120-ex01-answer" data-mb-for="ch120-ex01">

对三阶不交叉分拆，全单点分拆有一个（补为全块），贡献 $b_1^3a_3$；全块分拆有一个（补为全单点），贡献 $\gamma^2 b_3a_1^3$；其余三个二块分拆各由一对和一单点构成，其补也有两个块，块大小为二和一，因此每个贡献 $\gamma b_1 b_2 a_1 a_2$。求和得到
$$
m_3(\nu)=b_1^3 a_3+3\gamma b_1 b_2 a_1a_2+\gamma^2 b_3 a_1^3.
$$
若 $B_n$ 为单位阵，所有 $b_j=1$，恢复 (112.3) 的一般总体三阶矩公式。

</div>

<div data-mb-solution="ch120-ex02-answer" data-mb-for="ch120-ex02">

根据常数谱的 S 变换，$S_{H_A}=1/2,S_{H_B}=1/3$，故 (120.4) 给 $S_\nu(w)=1/[6(1+w/2)]$。这正是 $6$ 倍 MP 参数 $1/2$ 的 S 变换，其均值六、方差 $6^2(1/2)=18$，谱带端点 $6(1\pm1/\sqrt2)^2$。直接代入 $A_p=2I_p,B_n=3I_n$ 时样本矩阵就是 $6X_nX_n^*/n$，因此也从高斯 Gram 直接得到同样的整体谱律。

</div>

<div data-mb-solution="ch120-ex03-answer" data-mb-for="ch120-ex03">

MP 参数 $\alpha$ 和 $\beta$ 的 S 变换分别是 $(1+\alpha w)^{-1}$ 和 $(1+\beta w)^{-1}$。所以可分离谱的 S 变换为
$$
[(1+\alpha w)(1+\gamma w)(1+\beta\gamma w)]^{-1}.
$$
它对应于参数 $\alpha,\gamma,\beta\gamma$ 的三个自由 MP 因子的正谱乘积。由常数项与一次项公式得到均值一、二阶矩 $1+\alpha+\gamma+\beta\gamma$。也可用 (120.3) 的前两阶矩公式，代入 $a_1=b_1=1,a_2=1+\alpha,b_2=1+\beta$ 核对。

</div>

<div data-mb-solution="ch120-ex04-answer" data-mb-for="ch120-ex04">

降维后有效长宽比为 $\gamma r/c=2(1/2)/(1/3)=3$，非零块缩放为 $abc=2$。总体样本谱为 $(1/2)\delta_0+(1/2)(x\mapsto2x)_\#\mu_3$。其零质量为 $1/2+(1/2)(1-1/3)=5/6$，正连续谱两端为 $2(1\pm\sqrt3)^2$，整体均值为 $(1/2)\cdot2\cdot1=1$。这也等于总体两侧的一阶矩乘积 $(ar)(bc)=1$。

</div>

<div data-mb-solution="ch120-ex05-answer" data-mb-for="ch120-ex05">

由 (120.2)，前三个自由累积量为 $\kappa_1=1$、$\kappa_2=2\cdot2=4$、$\kappa_3=2^2\cdot5=20$。所以前三矩为一、$4+1=5$、$20+3\cdot4+1=33$。独立代入 (120.3) 的低阶公式和习题 120.1 的三阶公式，此时 $a_k=1$，所得 $m_1=1$、$m_2=1+2\cdot2=5$、$m_3=1+3\cdot2\cdot2+2^2\cdot5=33$，与累积量重建一致。

</div>

## 第一百二十一章

<div data-mb-solution="ch121-ex01-answer" data-mb-for="ch121-ex01">

耦合方程变为 $d=1/(1+c)$、$c=1/(1+d)$。第一式给 $d+dc=1$，第二式给 $c+dc=1$，相减即 $d=c$，因而 $d^2+d-1=0$ 的唯一正根为 $d=c=(\sqrt5-1)/2$。由 (121.4)，$m_\nu(-1)=1/(1+c)=d$。MP 参数一的伴随变换与样本变换相同，其负轴公式 $-1=-1/v+1/(1+v)$ 化简为 $v^2+v-1=0$，正根一致。

</div>

<div data-mb-solution="ch121-ex02-answer" data-mb-for="ch121-ex02">

$d=1/(6+2c)$、$c=3/(1+3d)$。代回得 $d(6+6/(1+3d))=1$，乘以 $1+3d$ 并化简为 $18d^2+9d-1=0$。因为常数项负而二次项正，只有一个非负根，$d=(\sqrt{17}-3)/12$。$c$ 即由第二式唯一确定，$m_\nu(-6)=1/(6+2c)=d$。非零均值常数模型也可直接看成 $6$ 倍 MP 参数 $1/2$，其负轴预解式为原 MP 测度在 $-1$ 处的正 Stieltjes 变换除以六，数值同样是上述根。

</div>

<div data-mb-solution="ch121-ex03-answer" data-mb-for="ch121-ex03">

对每个正 $a$，有 $a/(s+c_i a)<1/c_i$，故
$$
\gamma\int\frac{a^2}{(s+c_ia)^2}dH_A
<\frac{\gamma}{c_i}\int\frac{a}{s+c_i a}dH_A
=\frac{d_i}{c_i}.
$$
严格性来自 $s>0$ 与正轴总体质量 $r_A>0$。同样在正 $b$ 处有 $b/(1+b d_i)<1/d_i$，推出 $Q_{ii}<c_i/d_i$，严格性来自 $r_B>0$。若错误地允许两者等号，Cauchy–Schwarz 只能推出 $P_{12}Q_{12}\le1$，不再与不同两解必有乘积一的等式矛盾；因此严格不等式是唯一性证明的关键。

</div>

<div data-mb-solution="ch121-ex04-answer" data-mb-for="ch121-ex04">

两侧有效非零比例为 $r_A=2/3,r_B=1/2$。$\gamma=1/2$ 时，样本零质量为 $\max(1/3,1-(1/2)/(1/2))=1/3$，伴随零质量为 $\max(1-(1/2)(2/3),1/2)=2/3$，主导瓶颈是变量总体端的秩亏损。$\gamma=2$ 时，样本零质量为 $\max(1/3,1-(1/2)/2)=3/4$，伴随零质量为 $\max(1-2(2/3),1/2)=1/2$，主导瓶颈是加权后的有效样本数量不足。这些原子公式仅需要原总体谱的极限非零质量，而不需要计算完整连续密度。

</div>

<div data-mb-solution="ch121-ex05-answer" data-mb-for="ch121-ex05">

记新的标量为 $d_s^{(k)},c_s^{(k)}$。取 $d_s^{(k)}=d_{s/k}/k$、$c_s^{(k)}=k c_{s/k}$，则第一式右边
$$
\gamma\int\frac{a}{s+k c_{s/k}a}dH_A(a)=d_{s/k}/k .
$$
第二式右边 $\int kb/(1+kb\,d_{s/k}/k)dH_B(b)=k c_{s/k}$，两式均成立，由唯一性这就是新模型的解。新谱的负轴变换为 $\int[s+k c_{s/k}a]^{-1}dH_A(a)=k^{-1}m_\nu(-s/k)$。若 $\nu^{(k)}$ 是将 $\nu$ 经 $x\mapsto kx$ 推前，直接积分其负轴变换同样为 $k^{-1}m_\nu(-s/k)$，由变换唯一性得到新谱等于该尺度推前。

</div>

## 第一百二十二章

<div data-mb-solution="ch122-ex01-answer" data-mb-for="ch122-ex01">

由 (122.3)，$d_s\le\gamma a_1/s\to0$、$c_s\le b_1$。所以在 $c_s$ 的表达式中对 $s\to\infty$ 用支配收敛，得到 $c_s\to b_1$；再将第一式乘以 $s$，得到
$$
s d_s=\gamma\int\frac{a}{1+a c_s/s}dH_A(a)\to\gamma a_1.
$$
由 (122.4)，$s^2\mathcal I'(s)=-c_s(s d_s)/\gamma\to-a_1b_1$，与 $\mathcal I(s)$ 的首项 $a_1b_1/s$ 一致。若某一均值为零，则谱为零点质量，导数极限同样为零。

</div>

<div data-mb-solution="ch122-ex02-answer" data-mb-for="ch122-ex02">

由习题 121.1，$d_1=c_1=(\sqrt5-1)/2=\phi^{-1}$，且 $1+\phi^{-1}=\phi$。因此 (122.5) 给
$$
\mathcal I(1)=\log(1+c_1)+\log(1+d_1)-c_1 d_1
=2\log\phi-\phi^{-2}.
$$
其中乘积减项不可省略；若只累加两个对数项，结果便无法与预解式导数及归一化条件 (122.4) 一致。

</div>

<div data-mb-solution="ch122-ex03-answer" data-mb-for="ch122-ex03">

对任意固定 $x\ge0$，函数 $s\mapsto\log(1+x/s)$ 的一阶导数为 $1/(s+x)-1/s\le0$，二阶导数为 $1/s^2-1/(s+x)^2\ge0$。因此 $\mathcal I(s)$ 非增且凸；固定正 $s$ 的小邻域内导数都有统一上界，故亦可直接在积分内求导。若 $\nu((0,\infty))>0$，两种被积导数在正谱部分分别严格负和严格正，故 $\mathcal I$ 严格递减且严格凸。若全部谱为零点质量，则 $\mathcal I$ 恒为零。

</div>

<div data-mb-solution="ch122-ex04-answer" data-mb-for="ch122-ex04">

在解处，对 $(d,c)$ 的二阶导数分别是 $-\gamma^{-1}Q_s$、$-\gamma^{-1}P_s$，混合导数为 $-\gamma^{-1}$。于是 Hessian 为 $-\gamma^{-1}\begin{pmatrix}Q_s&1\\1&P_s\end{pmatrix}$，其行列式 $(P_sQ_s-1)/\gamma^2<0$，严格性由定理 121.3 的正解比较给出。实对称二阶矩阵行列式为负意味着有一个正、一个负特征值；在正解处的小邻域中可沿不同方向分别增大与减小 $F$，因此它是鞍点，不是联合最小值。若某一总体完全为零，退化解与公式可直接核对，不能把此正域内的鞍点论证当作边界优化证明。

</div>

<div data-mb-solution="ch122-ex05-answer" data-mb-for="ch122-ex05">

这里 $a_1=2,a_2=4,b_1=3,b_2=9,\gamma=1/2$，所以 $m_1=6$、$m_2=4\cdot9+(1/2)\cdot4\cdot9=54$。由对数 Taylor 展开，
$$
\mathcal I(s)=\frac6s-\frac{27}{s^2}+O(s^{-3}).
$$
直接缩放 MP 参数 $1/2$，其一、二阶矩分别为一与 $3/2$，将变量乘以六后分别为六与 $6^2(3/2)=54$，所以同一展开从高斯 Gram 的简单缩放也可以得到。

</div>

## 第一百二十三章

<div data-mb-solution="ch123-ex01-answer" data-mb-for="ch123-ex01">

$r_A=2/3,r_B=1/2$，$\gamma=2$，故 (123.1) 给 $\min(2/3,(1/2)/2)=1/4$。因此 $\mathcal I(s)$ 在主对数尺度的系数为 $1/4$，其余 $3/4$ 的样本谱质量在零原子。本章精确常数 (123.4) 的推导假定两个总体谱均支撑在严格正的紧区间，而这里两侧总体都有零原子，$L_A,L_B$ 的完整测度对数积分均为负无穷。不能直接代入该常数式，必须先处理总体有效秩与非零尺度。

</div>

<div data-mb-solution="ch123-ex02-answer" data-mb-for="ch123-ex02">

白总体时 $\int(1+b d_0)^{-1}dH_B=(1+d_0)^{-1}$，令它等于 $1-\gamma$ 得 $d_0=\gamma/(1-\gamma)$、$c_0=\gamma/d_0=1-\gamma$。又 $L_A=0$，所以由 (123.4)，
$$
C_\gamma=\log(1-\gamma)+\gamma^{-1}\log(1/(1-\gamma))-1
=(1-1/\gamma)\log(1-\gamma)-1 .
$$
当 $\gamma\uparrow1$，$(1-1/\gamma)\log(1-\gamma)=-(1-\gamma)\log(1-\gamma)/\gamma\to0$，故常数趋于 $-1$，与比例一的精确常数一致。

</div>

<div data-mb-solution="ch123-ex03-answer" data-mb-for="ch123-ex03">

$e_0$ 的方程是 $1/(1+a e_0)=1-1/\gamma$，解得 $e_0=1/[a(\gamma-1)]$，$D_0=a(\gamma-1)$。因此
$$
C_\gamma=\log\frac{\gamma}{\gamma-1}
+\frac1\gamma\left(\log(ab(\gamma-1))-1\right).
$$
若 $a$ 乘以 $t>0$，$e_0$ 缩小 $t$ 倍，而 $D_0$ 乘以 $t$，所以第一项不变，第二项只增大 $(1/\gamma)\log t$。该变化也来自正谱全部乘以 $t$，非零谱质量为 $1/\gamma$，因此非零部分对数矩增加恰为该质量乘 $\log t$。

</div>

<div data-mb-solution="ch123-ex04-answer" data-mb-for="ch123-ex04">

总体对数矩分别为 $L_A=\frac12\log1+\frac12\log4=\log2$、$L_B=\log2$，故常数为 $\log4-1$。第一逆矩为 $A_{-1}=1/2+1/8=5/8$、$B_{-1}=1/2$，乘积为 $5/16$。由 (123.7)，
$$
\mathcal I(s)=\log(1/s)+\log4-1+\frac{\sqrt5}{2}\sqrt s+o(\sqrt s).
$$
整体主对数系数是一（两侧正谱且比例一时没有零原子），而次阶平方根的系数由两侧总体的第一逆矩精确决定。

</div>

<div data-mb-solution="ch123-ex05-answer" data-mb-for="ch123-ex05">

方程等价于 $\int b d_0/(1+b d_0)dH_B(b)=\gamma$。因为总体与零隔开，左边是从零严格增至一的函数；故 $\gamma\downarrow0$ 迫使 $d_0\downarrow0$。再除以 $d_0>0$，由支配收敛得 $\gamma/d_0\to b_1>0$，即 $d_0/\gamma\to1/b_1$、$c_0\to b_1$。同时 $\log(1+b d_0)/d_0\to b$，且由 $\log(1+t)\le t$ 可用 $b$ 支配，故
$$
\gamma^{-1}\int\log(1+b d_0)dH_B
=\frac{d_0}{\gamma}\int\frac{\log(1+b d_0)}{d_0}dH_B\longrightarrow1.
$$
代入欠参数化常数第一式，后一极限正好与负一项抵消，最终 $C_\gamma\to L_A+\log b_1$。这与有效样本数远超变量维数时，样本协方差总体谱趋向样本平均权重 $b_1$ 乘变量总体谱的现象相符。

</div>

## 第一百二十四章

<div data-mb-solution="ch124-ex01-answer" data-mb-for="ch124-ex01">

$N=2$ 时联合密度对 $d\theta_1d\theta_2/(2\pi)^2$ 为 $\frac12|e^{i\theta_1}-e^{i\theta_2}|^2=1-\cos(\theta_1-\theta_2)$。设 $\phi=(\theta_1-\theta_2)\bmod2\pi$，换变量并积分其中一个均匀的绝对角度，得 $\phi$ 对 $d\phi/(2\pi)$ 的密度为 $1-\cos\phi$，即对 Lebesgue 测度的密度为 $(1-\cos\phi)/(2\pi)$。独立均匀角的相对角仍为均匀分布，密度恒为 $1/(2\pi)$；Haar 酉谱的相对角在零附近密度为 $\phi^2/(4\pi)+O(\phi^4)$，体现短距离排斥。

</div>

<div data-mb-solution="ch124-ex02-answer" data-mb-for="ch124-ex02">

由 (124.3)，$\mathbb E |p_1|^2=1,\ \mathbb E |p_2|^2=2,\ \mathbb E |p_5|^2=3$（最后一个因阶数超过维数而饱和）。不同正阶的带共轭协方差为零，且全部不带共轭的二阶矩也为零。由于这些变量均值零，协方差就是相应二阶积期待。不过非高斯变量的零协方差并不保证独立，必须进一步检查高阶联合矩或联合分布。下一章会在稳定次数条件下给出这些联合矩的精确公式。

</div>

<div data-mb-solution="ch124-ex03-answer" data-mb-for="ch124-ex03">

非零 Fourier 系数为 $\widehat f(\pm1)=1$、$\widehat f(2)=3/(2i)$、$\widehat f(-2)=-3/(2i)$，且常数项零。因此均值零，方差
$$
2\min(1,N)+\frac92\min(2,N).
$$
当 $N=1$，结果为 $2+9/2=13/2$；当 $N\ge2$，结果为 $2+9=11$。这也可通过将统计写为 $2\operatorname{Re} p_1+3\operatorname{Im}p_2$、利用零交叉协方差与各分量实虚方差求得。

</div>

<div data-mb-solution="ch124-ex04-answer" data-mb-for="ch124-ex04">

$N=1$ 时 Haar 特征角 $\theta$ 均匀分布，$L_1(f)=f(\theta)$，其均值为 $\widehat f(0)$。经典 Fourier Parseval 恒等式给 $\mathbb E|f(\theta)|^2=\sum_{k\in\mathbb Z}|\widehat f(k)|^2$，所以方差是 $\sum_{k\ne0}|\widehat f(k)|^2$。在 (124.4) 中，$\min(|k|,1)$ 恰为非零频率的指示函数，故公式完全一致。

</div>

<div data-mb-solution="ch124-ex05-answer" data-mb-for="ch124-ex05">

该 Fourier 级数由 $\sum k^{-2}<\infty$ 一致绝对收敛，正负频率的系数均为 $\widehat f(\pm k)=1/(2k^2)$。由 (124.4)，方差为 $\frac12\sum_{k\ge1}\min(k,N)/k^4$，极限为 $\frac12\sum_{k\ge1}k^{-3}=\zeta(3)/2$。两者差为
$$
\frac12\sum_{k>N}\frac{k-N}{k^4}
\le\frac12\sum_{k>N}k^{-3}\le \frac1{4N^2}.
$$
因此方差极限不仅有限，还可得到显式的有限维误差上界。

</div>

## 第一百二十五章

<div data-mb-solution="ch125-ex01-answer" data-mb-for="ch125-ex01">

$|\operatorname{Tr}U|^6=|p_1^3|^2$ 对应分拆 $(1,1,1)$，其中 $m_1=3$，$z_\rho=1^3 3!=6$，故期待为六。$|\operatorname{Tr}U^3|^2=|p_3|^2$ 对应分拆 $(3)$，$z_\rho=3^1 1!=3$，故期待为三。二者的分拆大小都是三，而 $N\ge3$ 满足定理 125.3 的稳定次数条件。

</div>

<div data-mb-solution="ch125-ex02-answer" data-mb-for="ch125-ex02">

第一项等于 $|p_1^2p_2|^2$，对应分拆 $(2,1,1)$，总大小四，$z_\rho=2^1 1!\cdot1^2 2!=4$，故期待为四。第二项是 $p_{(1,1)}$ 与 $p_{(2)}$ 的内积，两个分拆同为总大小二，但不相同；由稳定公式期待为零。这一次并非两个总次数不同而由整体相位不变性消去，而是同一次数中的幂和基已经正交。

</div>

<div data-mb-solution="ch125-ex03-answer" data-mb-for="ch125-ex03">

对两个变量，$s_{(2)}=(z_1^3-z_2^3)/(z_1-z_2)=z_1^2+z_1z_2+z_2^2$，而 $s_{(1,1)}=z_1z_2$。因此 $p_1^2=s_{(2)}+s_{(1,1)}$，$p_2=s_{(2)}-s_{(1,1)}$。由 Schur 基的归一正交性，
$$
\mathbb E(p_1^2\overline{p_2})=1-1=0,\qquad
\mathbb E|p_1^2|^2=2,\quad\mathbb E|p_2|^2=2.
$$
这与 $(1,1)$ 和 $(2)$ 的 $z_\rho$ 分别为二的稳定公式一致。

</div>

<div data-mb-solution="ch125-ex04-answer" data-mb-for="ch125-ex04">

函数常数项为零，统计量等于 $\operatorname{Re}p_1+\operatorname{Im}p_3$。由定理 125.4，$p_1$ 与 $p_3$ 在极限中是相互独立、复方差分别为一与三的中心复高斯，所以 $\operatorname{Re}p_1$ 的实方差极限为 $1/2$，$\operatorname{Im}p_3$ 的方差极限为 $3/2$，总方差为二。或者从 $\widehat f(\pm1)$ 与 $\widehat f(\pm3)$ 的绝对值均为 $1/2$，代入 (125.6) 的方差公式也得到 $2(1+3)/4=2$。

</div>

<div data-mb-solution="ch125-ex05-answer" data-mb-for="ch125-ex05">

设弧段为 $[u,u+L]$（角度参数按 $2\pi$ 取模），$0<L<2\pi$。当 $k\ne0$，直接积分得
$$
\widehat f(k)=e^{-ik(u+L/2)}\frac{\sin(kL/2)}{\pi k}.
$$
于是 $\sum_{k\ne0}|k||\widehat f(k)|^2=(2/\pi^2)\sum_{k\ge1}\sin^2(kL/2)/k$。用 $2\sin^2(kL/2)=1-\cos(kL)$，且 $L$ 不为 $2\pi$ 的整数倍，$\cos(kL)$ 的部分和由等比公式一致有界，Dirichlet 判别法说明 $\sum\cos(kL)/k$ 收敛，而 $\sum1/k$ 发散，所以所需半范数发散。作为适用但非有限三角多项式的例子，可取 $f(\theta)=\sum_{k\ge1}k^{-2}\cos(k\theta)$，习题 124.5 已证明其半范数平方为有限的 $\zeta(3)/2$，故满足 CLT 条件。

</div>

## 第一百二十六章

<div data-mb-solution="ch126-ex01-answer" data-mb-for="ch126-ex01">

$N=1$ 时 $U=e^{i\Theta}$，其中 $\Theta$ 均匀，且 $|1-e^{i\Theta}|=2|\sin(\Theta/2)|$。故对数为 $\log(2|\sin(\Theta/2)|)$。由 (126.4) 的径向 $L^2$ 极限，该函数的 Fourier 级数为 $-\sum_{j\ge1}\cos(j\Theta)/j$，没有常数项，所以均值零。由正交性，其方差 $\frac12\sum_{j\ge1}1/j^2=\pi^2/12$。尽管函数在零角处有对数奇性，该点概率为零且对数平方可积，故方差有限。

</div>

<div data-mb-solution="ch126-ex02-answer" data-mb-for="ch126-ex02">

$u=e_2$ 给 $v=e_1-e_2,c=1$，由 $R=I-vv^*$ 得前两个坐标上的块为
$$
\begin{pmatrix}1&0\\0&1\end{pmatrix}-
\begin{pmatrix}1&-1\\-1&1\end{pmatrix}
=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
其余坐标均保持恒等，且前块把 $e_1$ 变为 $e_2$、把 $e_2$ 变为 $e_1$。直接计算其共轭转置乘自身为单位阵；这例中 $R$ 甚至是实对称 involution，而一般复球面向量对应的秩一酉变换未必具有实反射的所有特性。

</div>

<div data-mb-solution="ch126-ex03-answer" data-mb-for="ch126-ex03">

$R_2^2$ 为均匀 $[0,1]$ 变量，故 $\mathbb E R_2^{2j}=1/(j+1)$。方差为
$$
\frac12\sum_{j\ge1}\frac1{j^2(j+1)}
=\frac12\sum_{j\ge1}\left(\frac1{j^2}-\frac1j+\frac1{j+1}\right)
=\frac12\left(\frac{\pi^2}{6}-1\right).
$$
最后两项的部分和望远镜相消，极限为负一。该方差比维数一的因子方差 $\pi^2/12$ 小 $1/2$，与随因子维数增大而集中到零的现象一致。

</div>

<div data-mb-solution="ch126-ex04-answer" data-mb-for="ch126-ex04">

由 (126.7)，方差减去 $\frac12\log N$ 后是
$$
\frac12\left(\sum_{j=1}^N\frac1j-\log N\right)+\frac N2\sum_{j>N}\frac1{j^2}.
$$
第一括号趋于 Euler 常数 $\gamma_{\rm E}$；而积分比较给 $1/(N+1)\le\sum_{j>N}j^{-2}\le1/N$，所以第二项趋于 $1/2$。故所求极限为 $(\gamma_{\rm E}+1)/2$。这比仅由独立因子方差主阶得到 $O(1)$ 余项提供了更精确的常数。

</div>

<div data-mb-solution="ch126-ex05-answer" data-mb-for="ch126-ex05">

当 $Z_k=r e^{i\theta}$、$r<1$，解析对数的实部和虚部分别为 $-\sum_{j\ge1}(r^j/j)\cos(j\theta)$ 与 $-\sum_{j\ge1}(r^j/j)\sin(j\theta)$。对固定 $r$ 用角度正交性，两者条件均值零、条件方差同为 $\frac12\sum_{j\ge1} r^{2j}/j^2$、条件乘积均值零。再按 $r$ 积分即得所述结果。不过二者并不独立：$1-Z_k=e^{L_k+i\Theta'_k}$ 位于以一为中心的单位圆盘内，因而 $e^{L_k}\le2\cos\Theta'_k$。例如 $L_k>0$ 与 $|\Theta'_k|>\pi/3$ 的事件分别有正概率，却不可能同时发生。零协方差只是二阶统计结论。

</div>

## 第一百二十七章

<div data-mb-solution="ch127-ex01-answer" data-mb-for="ch127-ex01">

$a=1$ 时单因子比为 $(k+1)/k$，故 $M_N(1)=N+1$。当 $a=2$，单因子比为
$\Gamma(k)\Gamma(k+4)/\Gamma(k+2)^2=(k+2)(k+3)/(k(k+1))$。分别对两个分式累乘并望远镜化简得到
$$
M_N(2)=\frac{(N+1)(N+2)}2\cdot\frac{(N+2)(N+3)}6
=\frac{(N+1)(N+2)^2(N+3)}{12}.
$$
它们的主项分别为 $N$ 与 $N^4/12$，指数正是 $a^2=1,4$，并确定了 $C(1)=1,C(2)=1/12$。

</div>

<div data-mb-solution="ch127-ex02-answer" data-mb-for="ch127-ex02">

对 $r=3$，系数 $1-2^{-2}=3/4$；$\psi_2(k)=-2\sum_{\ell\ge0}(k+\ell)^{-3}$。交换绝对收敛和式，$\sum_{k\ge1}\psi_2(k)=-2\sum_{j\ge1}j/j^3=-2\zeta(2)$，故三阶经典累积量极限为 $-3\zeta(2)/2$。对 $r=4$，系数 $7/8$、$\psi_3(k)=6\sum_{\ell\ge0}(k+\ell)^{-4}$，所以四阶极限为 $(21/4)\zeta(3)$。标准化对数需要除以其标准差，而方差趋于无穷，标准化的三、四阶累积量分别还要除以方差的 $3/2$ 次与二次方，所以二者趋零。原始未标准化累积量的有限非零极限并不和标准化高斯结论矛盾。

</div>

<div data-mb-solution="ch127-ex03-answer" data-mb-for="ch127-ex03">

当 $\theta$ 在零附近，$|1-e^{i\theta}|=2|\sin(\theta/2)|$ 与 $|\theta|$ 具有正的上下常数倍比较。故单位圆角积分的奇性由 $\int_0^\delta \theta^{-p}d\theta$ 决定，后者有限恰当 $p<1$。其余角度上函数有界，故有限性阈值正是一。由 (126.3)，任意 $N$ 的特征多项式仍然包含独立的维数一因子，其他因子严格正，不能抵消此因子的无穷负次矩；而 $p<1$ 对应 $a=-p/2>-1/2$，由定理 127.2 保证整个乘积的相关矩有限。

</div>

<div data-mb-solution="ch127-ex04-answer" data-mb-for="ch127-ex04">

记 $b=1/2-\varepsilon>0$，取 $a=-b$。事件 $L_N\le-x\log N$ 上，$e^{-2bL_N}\ge N^{2bx}$，故
$$
\Pr(L_N\le-x\log N)\le N^{-2bx} M_N(-b)
=O_{b,x}(N^{b^2-2bx}).
$$
代入 $b=1/2-\varepsilon$，指数为 $1/4-x+(2x-1)\varepsilon+\varepsilon^2$。对每个固定 $\varepsilon$ 先取 $N\to\infty$ 的对数上极限，再令 $\varepsilon\downarrow0$，得 $\limsup_N\log\Pr(L_N\le-x\log N)/\log N\le1/4-x$。不能直接令 $a=-1/2$，因为此时 Mellin 矩发散；这里也不主张该尾界指数精确等于真实衰减指数。

</div>

<div data-mb-solution="ch127-ex05-answer" data-mb-for="ch127-ex05">

由习题 127.1，
$$
\frac{M_N(2)}{M_N(1)^2}
=\frac{(N+2)^2(N+3)}{12(N+1)}
\sim\frac{N^2}{12}.
$$
这正是随机变量 $|D_N|^2/\mathbb E|D_N|^2$ 的二阶矩，所以它不是有界的，并且其方差也发散。标准化对数的高斯极限只描述相对典型的 $\sqrt{\log N}$ 波动尺度；指数函数对应的未有界矩测试对较大的正对数尾部很敏感，不能由分布弱收敛自动传递。

</div>

## 第一百二十八章

<div data-mb-solution="ch128-ex01-answer" data-mb-for="ch128-ex01">

由 (128.1) 的一次与二次系数，$F_N'(0)=-p_1$，$F_N''(0)=-p_2$。定理 124.3 给 $\mathbb E|F_N'(0)|^2=\min(1,N)=1$、$\mathbb E|F_N''(0)|^2=\min(2,N)$，以及 $\mathbb E[F_N'(0)\overline{F_N''(0)}]=\mathbb E[p_1\overline{p_2}]=0$。极限场相应导数为 $-Z_1$ 和 $-\sqrt2 Z_2$，所以极限不仅协方差一致，而且已知二者是独立复高斯。

</div>

<div data-mb-solution="ch128-ex02-answer" data-mb-for="ch128-ex02">

由 (128.5)，实部协方差为 $-\frac12\log|1-r(-r)|=-\frac12\log(1+r^2)<0$。两个实部方差均为 $-\frac12\log(1-r^2)>0$，所以相关系数为
$$
\frac{\log(1+r^2)}{\log(1-r^2)}<0 .
$$
两个内点使用的 Fourier 模式在奇数阶上相位相反而偶数阶相同，两类贡献的加权和产生这个负值；高斯场并不是每对位置都正相关。

</div>

<div data-mb-solution="ch128-ex03-answer" data-mb-for="ch128-ex03">

局部一致收敛的解析级数可逐项求导，得 $F'(z)=-\sum_{k\ge1}\sqrt k\,Z_k z^{k-1}$。由独立复高斯的正交性和平方可和性，$\mathbb E|F'(z)|^2=\sum_{k\ge1}k|z|^{2k-2}=(1-|z|^2)^{-2}$。定理 128.3 给固定点导数的分布极限为 $F'(z)$，而有限维导数的二阶绝对矩也可直接由 (124.3) 计算为 $\sum_{k\ge1}\min(k,N)|z|^{2k-2}$，按支配收敛趋于同一值。这避免了仅凭弱分布收敛就交换无界二阶矩的误区。

</div>

<div data-mb-solution="ch128-ex04-answer" data-mb-for="ch128-ex04">

$z=1/2$ 给 $q=|z|^2=1/4$，复方差极限 $V_\infty=-\log(3/4)=\log(4/3)$。有限方差只在 $k>N$ 时用 $N$ 替代 $k$，故
$$
0\le V_\infty-V_N=\sum_{k>N}\frac{k-N}{k^2}4^{-k}
\le\frac{4^{-(N+1)}}{(N+1)(1-1/4)}.
$$
这是关于 $N$ 的指数衰减上界。实部因伪协方差为零（见 (128.2)），方差为复方差的一半，故 $\log|D_N(1/2)|$ 的极限方差为 $\frac12\log(4/3)$。

</div>

<div data-mb-solution="ch128-ex05-answer" data-mb-for="ch128-ex05">

$1-r_N^2=2N^{-a}-N^{-2a}\sim2N^{-a}$，故
$\log(\min(N,(1-r_N^2)^{-1}))/\log N\to\min(1,a)$。由 (128.7) 及实部方差减半，所求极限为 $\frac12\min(1,a)$。这只确定了对数统计的二阶波动尺度；不同分布可以具有相同方差，且观察点 $r_N$ 移动到单位圆边界附近而不再受任意固定子圆盘的一致收敛控制。证明移动点的高斯极限还需使用下一章的稳定联合矩和截断误差控制。

</div>

## 第一百二十九章

<div data-mb-solution="ch129-ex01-answer" data-mb-for="ch129-ex01">

对固定 $0<\xi<1$，$\sum_{k\ge1}\xi^k/k=-\log(1-\xi)$，可由逐项积分几何级数直接推出。此值随 $\xi\uparrow1$ 发散，主项恰为 $\log(1/(1-\xi))$。在 (129.4) 中 $\delta=1-\xi$；当 $K$ 足够大以超过 $1/\delta$ 时，估计中的有效截止为 $1/\delta$，与上述无限级数的对数发散一致。若 $K$ 尚较小，则只保留 $\log K$ 的有限截断增长。

</div>

<div data-mb-solution="ch129-ex02-answer" data-mb-for="ch129-ex02">

两点都在单位圆，所以 $\beta_{11}=\beta_{22}=+\infty$。交叉距离 $|1-e^{-iN^{-1/3}}|\sim N^{-1/3}$，故 $\beta_{12}=\beta_{21}=1/3$。由 (129.6) 极限协方差矩阵为
$$
\begin{pmatrix}1&1/3\\1/3&1\end{pmatrix}.
$$
两个已经除以 $\sqrt{\log N/2}$ 的对数变量之差，其极限方差为 $1+1-2/3=4/3$，由于联合极限为高斯，差值也趋于均值零、方差 $4/3$ 的正态变量。

</div>

<div data-mb-solution="ch129-ex03-answer" data-mb-for="ch129-ex03">

第一点的自距离 $1-|z_{1,N}|^2=2N^{-2/5}-N^{-4/5}\sim2N^{-2/5}$，第二点自距离零，交叉距离恰等于 $N^{-2/5}$。故极限协方差矩阵是
$$
\begin{pmatrix}2/5&2/5\\2/5&1\end{pmatrix}.
$$
两个变量的归一化方差分别为 $2/5$ 和一，交叉协方差为 $2/5$，所以相关系数为 $(2/5)/\sqrt{(2/5)\cdot1}=\sqrt{2/5}$，不是 $2/5$。这是径向平滑后第一个变量自身方差已经变小的结果。

</div>

<div data-mb-solution="ch129-ex04-answer" data-mb-for="ch129-ex04">

由正文最后的固定角差公式，差 $\pi/3$ 时 $|1-e^{i\pi/3}|=1$，故未归一化协方差极限为零；差 $\pi$ 时 $|1-e^{i\pi}|=2$，协方差极限为 $-\tfrac12\log2$。两种情况下各变量方差都约为 $\frac12\log N$，因此归一化协方差均趋于零，定理 129.3 进一步给联合高斯极限，两分量在极限中独立。这不表示第二种情形原来未归一化的负相关项也趋于零。

</div>

<div data-mb-solution="ch129-ex05-answer" data-mb-for="ch129-ex05">

对任何固定矩阶 $m$，$m K_N/N\le m N^{-1/10}\to0$，所以稳定联合矩比较成立。在单位圆单点，截断的方差为 $\frac12\sum_{k\le K_N}k^{-1}\sim\frac9{20}\log N$，原方差为 $\frac12\log N+O(1)$，保留比例趋于 $9/10$。由 Fourier 不同频率正交，残余方差恰是两者之差，比例趋于 $1/10$，并没有在原归一化尺度下趋零。原截断 $N/(\log N)^2$ 仍保持 $mK_N<N$，同时丢失方差仅为 $O(\log\log N)=o(\log N)$，所以更适合推出完整对数统计的高斯极限。

</div>

## 第一百三十章

<div data-mb-solution="ch130-ex01-answer" data-mb-for="ch130-ex01">

$\widehat g(0)=1,\widehat g(\pm1)=\varepsilon/2$，其他系数为零，因此
$$
T_2(g)=\begin{pmatrix}1&\varepsilon/2\\\varepsilon/2&1\end{pmatrix},
\quad D_2(g)=1-\varepsilon^2/4 .
$$
由 (130.1)，这个值恰为 Haar 酉阵两个无序特征角的期待 $\mathbb E[(1+\varepsilon\cos\theta_1)(1+\varepsilon\cos\theta_2)]$。由于每个角边缘均匀，一次项均值零；二次项体现排斥产生的负角度相关，不应将这两个角当作独立均匀变量。

</div>

<div data-mb-solution="ch130-ex02-answer" data-mb-for="ch130-ex02">

由两变量行列式定义，$s_{(2)}(z_1,z_2)=(z_1^3-z_2^3)/(z_1-z_2)=z_1^2+z_1z_2+z_2^2$，$s_{(1,1)}(z_1,z_2)=z_1z_2$。令 $z_2=0$，得到前者为 $z_1^2$、后者为零。长度一的分拆 $(2)$ 在一变量时仍是该 Schur 多项式 $z_1^2$，而长度二的 $(1,1)$ 超出一变量的允许范围，特化为零，验证了引理。

</div>

<div data-mb-solution="ch130-ex03-answer" data-mb-for="ch130-ex03">

当 $f=2t\cos\theta$，只有 $a_1=t$，齐次项为 $P_m=t^m p_1^m/m!$。对应分拆 $(1,\ldots,1)$ 大小为 $m$，$z_\rho=m!$，故当 $N\ge m$ 时 $\|P_m\|^2=t^{2m}/m!$；较小维数的范数由定理 130.3 的特化论证不超过它。对所有 $m$ 求和，可得 $\mathbb E e^{X_N(f)}\le\sum t^{2m}/m!=e^{t^2}$，且当 $N\to\infty$ 逐项趋于上界并被可求和级数支配，因此极限正好为 $e^{t^2}$。这里的中心化常数为零。

</div>

<div data-mb-solution="ch130-ex04-answer" data-mb-for="ch130-ex04">

$N=1$ 时 $\theta$ 均匀，且 $e^{2t\cos\theta}=|e^{t e^{i\theta}}|^2$。对后一指数展开为 $\sum_{m\ge0}t^m e^{im\theta}/m!$，按角积分时只保留相同频率相乘的项，得到 $\mathbb E e^{X_1(f)}=\sum_{m\ge0}t^{2m}/(m!)^2$。由于 $m!>1$ 对 $m\ge2$ 成立，且 $t\ne0$ 时这些项严格正，所以该和严格小于 $\sum_{m\ge0}t^{2m}/m!=e^{t^2}$。有限维上界的严格性在这个最简单例子中可以直接看出。

</div>

<div data-mb-solution="ch130-ex05-answer" data-mb-for="ch130-ex05">

$f$ 的正频系数为 $a_1=1/2,a_2=1/(2i)$，常数项零。对 $tf$，$\sum k|t a_k|^2=t^2(1/4+2/4)=3t^2/4$，故 $\mathbb E e^{tX_N(f)}\le e^{3t^2/4}$，且维数无穷时趋于该值。标准中心高斯方差 $\sigma^2$ 的矩母函数是 $e^{\sigma^2 t^2/2}$，于此对应 $\sigma^2=3/2$，也可由 (124.4) 的高维 Fourier 方差 $2(1/4+2/4)$ 得到。

</div>

## 第一百三十一章

<div data-mb-solution="ch131-ex01-answer" data-mb-for="ch131-ex01">

$f=c+h$ 的均值系数为 $c$，中心化统计等于 $L_N(h)$，其半阶范数平方为三。因此 (131.2) 取 $t=1$ 给
$$
1\le e^{-Nc}D_N(e^{c+h})\le e^{3/2}.
$$
由 (131.4)，中间量当 $N\to\infty$ 趋于 $e^{3/2}$。也就是说，行列式主要由几何均值项 $e^{Nc}$ 控制，其余固定常数是 $\exp(\sigma_h^2/2)$；不需要假定 $h$ 本身是有界连续函数。

</div>

<div data-mb-solution="ch131-ex02-answer" data-mb-for="ch131-ex02">

该级数一致绝对收敛，$\widehat f(0)=0,\widehat f(\pm k)=1/(2k^2)$，故半阶平方和为 $\sigma_f^2=\frac12\sum_{k\ge1}k^{-3}=\zeta(3)/2<\infty$。强 Szegő 公式给 $\lim_N D_N(e^f)=\exp(\zeta(3)/4)$。由统一指数矩界或推论 131.3 的单侧证明，对于 $x\ge0$ 有
$$
\mathbb P(X_N(f)\ge x)\le\exp[-x^2/(2\sigma_f^2)]=\exp[-x^2/\zeta(3)].
$$
因原函数均值零，$X_N(f)$ 在这里正是未经额外中心化的 $L_N(f)$。

</div>

<div data-mb-solution="ch131-ex03-answer" data-mb-for="ch131-ex03">

行列式展开为 $\det(I-rU_N)=\sum_{k=0}^N(-r)^k e_k(z)$，其中 $e_k$ 是第 $k$ 个基本对称多项式，而 $e_0=1$。事实上 $e_k=s_{(1^k)}$：将 Vandermonde 行列式每行乘 $1+t z_i$，每列变为原幂次与提高一个幂次的线性组合；按列多线性展开时，若某个提高幂次的列之前紧邻一列未提高，就会产生两列相同而为零，故有效项只有最前 $k$ 列同时提高幂次。这些指数恰为 Schur 分拆 $(1^k)$，比较 $\prod_i(1+t z_i)$ 的系数即得该恒等式。因此由 (125.2)，所有 $e_k$ 两两正交且范数一，故
$$
\mathbb E|\det(I-rU_N)|^2=\sum_{k=0}^N r^{2k}
=\frac{1-r^{2(N+1)}}{1-r^2}.
$$
固定 $r<1$ 取极限为 $(1-r^2)^{-1}$，与 (131.6) 在 $a=1$ 时完全一致。

</div>

<div data-mb-solution="ch131-ex04-answer" data-mb-for="ch131-ex04">

代入 $r_N=e^{-c/N}$ 到有限维精确公式，得到
$$
\frac1N \mathbb E|\det(I-r_NU_N)|^2
=\frac{1-e^{-2c(N+1)/N}}{N(1-e^{-2c/N})}
\longrightarrow\frac{1-e^{-2c}}{2c}.
$$
若错误地把固定半径极限 $(1-r_N^2)^{-1}$ 代替有限维值，再除以 $N$，所得是 $1/(2c)$，多出因子误差 $1-e^{-2c}$。这是因为 $r_N^{2(N+1)}\to e^{-2c}$ 而不是零，所以 (131.6) 对这种移动半径并不能直接使用。固定参数的极限可能在临界尺度失去一致性。

</div>

<div data-mb-solution="ch131-ex05-answer" data-mb-for="ch131-ex05">

$g_+$ 对应指数 $a=1$，$g_-$ 对应 $a=-1/4$；二者均满足边界可积条件 $a>-1/2$。但 $\log g_\pm$ 的非零 Fourier 系数均为 $-a/|k|$，且 $a\ne0$，所以加权平方和包含 $a^2\sum_{k\ge1}1/k$，均不满足强 Szegő 半阶条件。由定理 127.2 的精确 Mellin Gamma 乘积和 (131.7)，二者 Toeplitz 行列式分别按 $N^{1}$（实际恰为 $N+1$）以及 $N^{1/16}$ 增长，后一项乘以有限常数 $C(-1/4)>0$。负指数的符号并不意味着其归一化行列式必按负幂衰减；决定幂阶的是指数平方。

</div>

## 第一百三十二章

[返回本章习题](132_orthogonal_polynomial_ensemble_characteristic_products.md#习题)

<div data-mb-solution="ch132-ex01-answer" data-mb-for="ch132-ex01">

在 $n=1$ 时随机点 $X$ 正是均匀概率测度，$\mathbb EX=0$，$\mathbb EX^2=1/3$。所以 $\mathbb E(z-X)(w-X)=zw+1/3$。首一多项式 $p_0=1,p_1(z)=z,p_2(z)=z^2-1/3$，范数 $h_0=1,h_1=1/3$。由 (132.2)，当 $z\ne w$ 时结果为
$$
\frac{z(w^2-1/3)-w(z^2-1/3)}{w-z}=zw+1/3.
$$
由 (132.4)，$h_1\mathcal K_2(z,w)=(1/3)(1+3zw)=zw+1/3$，也包括观测点重合的情形。

</div>

<div data-mb-solution="ch132-ex02-answer" data-mb-for="ch132-ex02">

奇偶性给 $p_3(z)=z^3-cz$。令它和 $p_1$ 正交，得 $c=(1/5)/(1/3)=3/5$，而和偶多项式自动正交。直接展开得到 $\mathbb E(z-X)^3=z^3+z$。由 (132.3)，行列式为
$$
\det\begin{pmatrix}z&z^2-1/3&z^3-3z/5\\1&2z&3z^2-3/5\\0&1&3z\end{pmatrix}
=z(3z^2+3/5)-3z(z^2-1/3)+z^3-3z/5=z^3+z.
$$
最末行使用二阶导数除以 $2!$；遗漏这个因子会使计算多出一倍。

</div>

<div data-mb-solution="ch132-ex03-answer" data-mb-for="ch132-ex03">

由固定权的 Hermite 多项式，$p_0(0)=1,p_1(0)=0,p_2(0)=-1/3,p_3(0)=0$。故 $\mathbb E Q_3(0)=p_3(0)=0$。平方范数之比由 (10.2) 给 $h_3/h_0=3!/3^3=2/9$、$h_3/h_2=3/3=1$。利用 (132.4)，
$$
\mathbb E Q_3(0)^2=h_3\sum_{j=0}^3p_j(0)^2/h_j=2/9+1/9=1/3.
$$
均值为零，所以方差也为 $1/3$，这与 (132.5) 不包含 $j=3$ 项的计算完全一致。归一化权里的三没有变成四。

</div>

<div data-mb-solution="ch132-ex04-answer" data-mb-for="ch132-ex04">

展开 $Q_n$ 的系数可知 $A=\sum_i x_i$，所以 $Q_n-p_n$ 的 $z^{n-1}$ 项系数为 $-(A-\mathbb EA)$。左侧的指定项系数是 $\mathbb E(A-\mathbb EA)^2$。右边为 $h_n\sum_{j<n}p_j(z)p_j(w)/h_j$，只有 $j=n-1$ 可能含该项，其系数为 $h_n/h_{n-1}$，因为多项式首一。故得到所需等式。GUE 中 $h_n/h_{n-1}=n/n=1$，正与矩阵对角独立坐标给出的迹方差一致。

</div>

<div data-mb-solution="ch132-ex05-answer" data-mb-for="ch132-ex05">

由 (132.4)，$\mathbb E Q_n(a)^2=h_n\sum_{j=0}^n p_j(a)^2/h_j\ge h_n/h_0>0$。任取互异的实点 $a_1,\ldots,a_n$，(132.5) 给协方差矩阵 $C=h_n V\operatorname{diag}(h_0^{-1},\ldots,h_{n-1}^{-1})V^\mathsf T$，其中 $V_{ij}=p_{j-1}(a_i)$。首一列变换使 $\det V=\Delta_n(a)\ne0$，而中间对角矩阵严格正定。因此 $C$ 严格正定。若超过 $n$ 个观测点，协方差矩阵的秩至多 $n$，所以严格正定在这一点数条件下不能继续推广。

</div>

## 第一百三十三章

[返回本章习题](133_christoffel_weight_transform_palm_kernel.md#习题)

<div data-mb-solution="ch133-ex01-answer" data-mb-for="ch133-ex01">

由第 132.1 题，$\mathcal K_2(x,y)=1+3xy$，且 $\mathcal K_2(x,0)=\mathcal K_2(0,0)=1$。所以 (133.4) 给 $\mathcal K^0(x,y)=3xy$。新权是 $d\nu=x^2d\mu$，次数小于一的空间只含常数，其范数平方 $\tilde h_0=\int x^2d\mu=1/3$，于是 $\widetilde{\mathcal K}_1(x,y)=3$。乘以 $R(x)R(y)=xy$ 恰给 $3xy$，核对成功。剩余点关于 $\mu$ 的概率密度为 $3x^2$，其积分为一。

</div>

<div data-mb-solution="ch133-ex02-answer" data-mb-for="ch133-ex02">

直接固定点后，两个点的间距平方给剩余点权 $(x-1/2)^2 d\mu$。其积分为 $1/3+1/4=7/12$，故所求条件密度相对于 $\mu$ 为 $12(x-1/2)^2/7$。核公式中 $k(x)=1+3x/2$、$G=7/4$，所以
$$
\mathcal K^a(x,y)=1+3xy-\frac{(1+3x/2)(1+3y/2)}{7/4}
=\frac{12}7(x-1/2)(y-1/2).
$$
取对角线恰给上述概率密度。若改以 Lebesgue 测度为参考，则还需乘 $\mathbf1_{[-1,1]}(x)/2$。

</div>

<div data-mb-solution="ch133-ex03-answer" data-mb-for="ch133-ex03">

此时 $R(x)=x^2-1/4$，$n=1$，故归一化比即 $\int R^2d\mu=1/5-1/6+1/16=23/240$。在原测度中 $h_0=1,h_1=1/3,h_2=\int(x^2-1/3)^2d\mu=4/45$。原投影核为 $1+3xy+(45/4)(x^2-1/3)(y^2-1/3)$。代入两点得
$$
G=\frac1{64}\begin{pmatrix}117&21\\21&117\end{pmatrix},\qquad \det G=\frac{207}{64}.
$$
由于 $\Delta_2(a)=1$，(133.5) 右侧是 $h_1 h_2\det G=(4/135)(207/64)=23/240$，与直接积分一致。

</div>

<div data-mb-solution="ch133-ex04-answer" data-mb-for="ch133-ex04">

在原空间 $\mathcal P_{<N}$ 中，第一次固定 $a_1$ 后，乘 $x-a_1$ 给新空间的等距实现 $V_1=\{f:f(a_1)=0\}$。在新权下固定 $a_2$ 时，剩余多项式 $g$ 应满足 $g(a_2)=0$；对应的原空间元素是 $f=(x-a_1)g$。由于 $a_2\ne a_1$，条件 $g(a_2)=0$ 等价于 $f(a_2)=0$。因此最终子空间是 $V_1\cap\{f:f(a_2)=0\}$，恰为一次固定两点得到的子空间。两个核若都以原 $\mu$ 为参考，都是投影到这一子空间的多项式核，所以相同（交换固定次序也相同）。若把 $a_2=a_1$，上述等价失效，重复根涉及不同的导数约束，不应当直接使用定理中的互异点 Gram 逆。

</div>

<div data-mb-solution="ch133-ex05-answer" data-mb-for="ch133-ex05">

以 $\mu$ 为参考，由各自一阶相关函数，期望差为
$$
\int_B[\mathcal K_N(x,x)-\mathcal K^a(x,x)]d\mu(x)=\int_B k(x)^\mathsf T G^{-1}k(x)d\mu(x).
$$
被积函数非负，因此差至少为零；积分扩展到全实轴只会增大，由 (133.6) 上界为 $q$。但这里比较的是两个不同点过程的分布均值，并未在同一概率空间构造任何耦合，更没有证明谱点逐个匹配的关系。例如两个过程若独立取样，即使均值差很小也可能取得明显不同的计数。要获得几乎必然的计数差界，需要额外耦合定理及验证，而这些不包含在本章的投影恒等式中。

</div>

## 第一百三十四章

[返回本章习题](134_determinantal_ensemble_multiplicative_tilt_void_condition.md#习题)

<div data-mb-solution="ch134-ex01-answer" data-mb-for="ch134-ex01">

原密度相对于 $\mu$ 为 $|\phi_1(x)|^2$，乘权 $h$ 后质量为 $g_h=\int h(x)|\phi_1(x)|^2d\mu(x)$。若 $g_h>0$，归一化后密度为 $h(x)|\phi_1(x)|^2/g_h$。式 (134.3) 中 $G_h$ 是标量 $g_h$，所以 $K^{(h)}(x,y)=\sqrt{h(x)h(y)}\phi_1(x)\overline{\phi_1(y)}/g_h$，核的对角线正好是同一个密度。若 $g_h=0$，全部质量在乘权后为零，不能作概率条件化。

</div>

<div data-mb-solution="ch134-ex02-answer" data-mb-for="ch134-ex02">

积分相对于 $\mu=dx/2$，故 $M_{11}=1/2$、$M_{22}=(3/2)\int_0^1x^2dx=1/2$、$M_{12}=M_{21}=\sqrt3/4$。所以
$$
M=\begin{pmatrix}1/2&\sqrt3/4\\\sqrt3/4&1/2\end{pmatrix},\qquad
C=\begin{pmatrix}1/2&-\sqrt3/4\\-\sqrt3/4&1/2\end{pmatrix},\qquad\det C=1/16.
$$
因此空区间概率为 $1/16$，$C^{-1}=\begin{pmatrix}8&4\sqrt3\\4\sqrt3&8\end{pmatrix}$。在 $B$ 上，利用 $v=(1,\sqrt3x)^\mathsf T$ 得条件强度为 $8+24x+24x^2$，在 $A$ 上为零。对 $[-1,0)$ 积分，其值为 $(8-12+8)/2=2$。原强度为 $1+3x^2$，在 $A$ 上积分为一，而条件强度对 $B$ 的积分比原来的同一区域强度多一，核对 (134.5)。

</div>

<div data-mb-solution="ch134-ex03-answer" data-mb-for="ch134-ex03">

按 (134.6) 的导数公式，特征值 $0,1$ 倾斜后不变，另外两个分别变成 $3(1/4)/(3/4+3/4)=1/2$、$3(3/4)/(1/4+9/4)=9/10$。因此均值为 $0+1+1/2+9/10=12/5$，方差为 $1/4+9/100=17/50$。因为原压缩有特征值一，空区间概率为零；即使有限正 $e^t$ 倾斜，这个特征值仍为一，不能通过普通条件概率给出 $N_A=0$ 的过程。

</div>

<div data-mb-solution="ch134-ex04-answer" data-mb-for="ch134-ex04">

条件强度和原强度之差在 $B$ 上为 $v(x)^*(C^{-1}-I)v(x)\ge0$，因为 $C\preceq I$ 且正定。故对 $D\subseteq B$ 取积分，差非负，而且不超过对全补集积分的值。后者按 (134.5) 正是 $\int_A K(x,x)d\mu(x)=\mathbb E N_A$。空窗口条件要求原来可能出现在 $A$ 的点都重新分布到补集；总点数固定，检测到空窗口后其他区域平均计数上升并不和谱排斥矛盾。它也没有声称任意两个独立抽取的配置能够逐点以同一方式配对。

</div>

<div data-mb-solution="ch134-ex05-answer" data-mb-for="ch134-ex05">

原密度乘权后第一次乘 $\prod_i h_1(x_i)/\det G_{h_1}$，然后再乘 $\prod_i h_2(x_i)$ 并以新的总质量归一化。由于乘积权就是 $\prod_i(h_1h_2)(x_i)$，两者相同。矩阵上令 $G_1=G_{h_1}$、$G_{12}=G_{h_1h_2}$。第一次倾斜后的列为 $u(x)=\sqrt{h_1(x)}G_1^{-1/2}v(x)$，对第二次权的 Gram 矩阵是 $G_2'=G_1^{-1/2}G_{12}G_1^{-1/2}$，正定，逆为 $G_1^{1/2}G_{12}^{-1}G_1^{1/2}$。代入第二次核公式，左右相应的 $G_1^{-1/2}$ 和 $G_1^{1/2}$ 抵消，得到 $\sqrt{h_1(x)h_2(x)h_1(y)h_2(y)}v(x)^*G_{12}^{-1}v(y)$，正是直接倾斜的核。

</div>

## 第一百三十五章

[返回本章习题](135_janossy_densities_and_conditional_spectral_mixtures.md#习题)

<div data-mb-solution="ch135-ex01-answer" data-mb-for="ch135-ex01">

第 134.2 题给 $\det C=1/16$、$C^{-1}=\begin{pmatrix}8&4\sqrt3\\4\sqrt3&8\end{pmatrix}$。在 $A$ 上取 $v(x)=(1,\sqrt3x)^\mathsf T$，故
$$
J_A(x,y)=8+12(x+y)+24xy,\qquad j_1^A(x)=\frac12+\frac32x+\frac32x^2.
$$
恰有一点评价按 (135.1) 为 $\int_0^1 j_1^A(x)dx/2=1/4+3/8+1/4=7/8$。压缩 $M$ 的两个特征值为 $\lambda_\pm=1/2\pm\sqrt3/4$，其和一、乘积 $1/16$。独立 Bernoulli 恰一个成功的概率为 $\lambda_++\lambda_--2\lambda_+\lambda_-=7/8$，一致。条件于恰有一个点的密度相对于 $\mu$ 为 $j_1^A/(7/8)$。

</div>

<div data-mb-solution="ch135-ex02-answer" data-mb-for="ch135-ex02">

若取第一个谱坐标、未取第二个，概率 $(1/4)(1-3/4)=1/16$；只取第二个概率 $(1-1/4)(3/4)=9/16$。故恰有一个点的概率 $10/16=5/8$，给定此事件后两个条件权重分别为 $1/10$、$9/10$。若对应的正交归一函数记为 $\eta_1,\eta_2$，两种秩一过程的强度分别为 $|\eta_1(x)|^2$ 和 $|\eta_2(x)|^2$，混合强度即 $(1/10)|\eta_1(x)|^2+(9/10)|\eta_2(x)|^2$，在 $A$ 上积分为一。

</div>

<div data-mb-solution="ch135-ex03-answer" data-mb-for="ch135-ex03">

第一坐标必被选中、第三坐标必不被选中，第二坐标以概率 $1/2$ 选中。因此恰一个点、恰两个点的概率各 $1/2$，前者的谱集合为 $\{1\}$，后者为 $\{1,2\}$，各自条件下均为确定的投影核。由于存在压缩特征值一，$\det C=0$、$C^{-1}$ 不存在，赔率公式 (135.2) 不能直接使用。但定理 135.2 无需可逆性，在原函数给定后仍由 (135.3) 给出所有正概率条件的位置分布。

</div>

<div data-mb-solution="ch135-ex04-answer" data-mb-for="ch135-ex04">

对 $J_A=\sum_j\omega_j\eta_j\overline{\eta_j}$ 的 $r$ 阶行列式用 Cauchy–Binet，得所有大小 $r$ 的谱集合的非负项 $\prod_{j\in I}\omega_j$ 乘以 $|\det[\eta_j(x_i)]_{i,j\in I}|^2$。后者对 $A^r$ 积分，由正交归一性及排列展开恰为 $r!$。零特征值视为赔率零而不必定义其函数，所以所得积分为 $r!\sum_{|I|=r}\prod_{j\in I}\omega_j=r!e_r(\omega)$。加上 $r=0$ 的空积，概率和为 $\det C\sum_{r=0}^N e_r(\omega)=\prod_j (1-\lambda_j)(1+\omega_j)=1$，验证归一化。

</div>

<div data-mb-solution="ch135-ex05-answer" data-mb-for="ch135-ex05">

原正交函数分别支撑于 $\{1,3\}$ 和 $\{2,4\}$，故原不带标号配置只有 $\{1,2\},\{1,4\},\{3,2\},\{3,4\}$ 四种可能，每个模平方行列式均为 $1/4$，对应各概率 $1/4$；同支撑的两个点行列式为零。窗口 $A=\{1,2\}$ 中点数分别为 $2,1,1,0$，故概率为 $1/4,1/2,1/4$（按 $0,1,2$ 顺序）。条件于恰一点，两个中间配置等可能，窗口位置均匀分布于 $1,2$。压缩特征值都是 $1/2$，独立 Bernoulli 选择的四个谱集合也是各 $1/4$；$\eta_1,\eta_2$ 分别为窗口上两个点的指示函数，选中集合就是窗口配置。定理 135.2 给完全相同的规律。空窗口条件则确定窗口没有点（其余两个点只能在 $3,4$），显然不是同一个条件过程。

</div>

## 第一百三十六章

[返回本章习题](136_cue_microscopic_sine_kernel_gap_limits.md#习题)

<div data-mb-solution="ch136-ex01-answer" data-mb-for="ch136-ex01">

若 $r=e^{2\pi it/N}\ne1$，则 $N^{-1}\sum_{j=0}^{N-1}r^j=(1-r^N)/(N(1-r))=e^{\pi i(N-1)t/N}\sin(\pi t)/(N\sin(\pi t/N))$。去掉相位因子即为 (136.1)，在零点由原和式或正弦比连续极限可知值为一。由 $u/\sin u=1+u^2/6+O(u^4)$，对固定 $L$ 一致有
$$
S_N(t)=S(t)+\frac{\pi^2t^2}{6N^2}S(t)+O_L(N^{-4}).
$$
因此可得到 (136.2) 的误差阶，且零点处修正常数项为零。

</div>

<div data-mb-solution="ch136-ex02-answer" data-mb-for="ch136-ex02">

对任意复系数 $c_i$，二次型 $\sum_{i,j}\overline{c_i}S(x_i-x_j)c_j=\int_{-1/2}^{1/2}|\sum_j c_j e^{-2\pi itx_j}|^2dt\ge0$。所以核矩阵非负定；由于 $S(0)=1$、$S$ 实偶，二阶行列式是 $\det\begin{pmatrix}1&S(x-y)\\S(x-y)&1\end{pmatrix}=1-S(x-y)^2$。在 $t\to0$ 时 $S(t)=1-\pi^2t^2/6+O(t^4)$，其平方为 $1-\pi^2t^2/3+O(t^4)$，故二阶相关函数的首个非零项为 $\pi^2t^2/3$。

</div>

<div data-mb-solution="ch136-ex03-answer" data-mb-for="ch136-ex03">

由 Gram 行列式界，$r$ 阶项的绝对值至多 $L^r/r!$。用 $r=m+1+k$ 表示所有余项，注意 $(m+1+k)!\ge(m+1)!k!$，得到
$$
\sum_{r=m+1}^\infty L^r/r!\le \frac{L^{m+1}}{(m+1)!}\sum_{k=0}^\infty L^k/k!=e^L\frac{L^{m+1}}{(m+1)!}.
$$
这个误差上界对全部 $s\in[0,L]$ 同时成立，也适用于有限 $N$ 级数的截断误差。

</div>

<div data-mb-solution="ch136-ex04-answer" data-mb-for="ch136-ex04">

压缩 Gram 的特征值 $\lambda_j$ 满足 $0\le\lambda_j\le1$ 且 $\sum_j\lambda_j=s$。由算术几何均值不等式，$E_N(s)=\prod_j(1-\lambda_j)\le(\sum_j(1-\lambda_j)/N)^N=(1-s/N)^N$。因 $s<N$ 使算术平均值严格正，此处等号恰在全部 $\lambda_j=s/N$ 时成立。然后由 $1-t\le e^{-t}$ 取 $t=s/N$，得到 $E_N(s)\le e^{-s}$。当 $s>0$ 时第二个不等式严格。

</div>

<div data-mb-solution="ch136-ex05-answer" data-mb-for="ch136-ex05">

$S(t)^2=1-(\pi^2/3)t^2+O(t^4)$。故在 $[0,s]^2$ 上，其积分等于 $s^2-(\pi^2/3)\int_0^s\int_0^s(x-y)^2dxdy+O(s^6)$。直接积分或使用两均匀点之差得到二次项积分为 $s^4/6$。于是 (136.8) 给
$$
\operatorname{Var}(X_s)=s-s^2+\pi^2s^4/18+O(s^6).
$$
泊松变量的同一均值 $s$ 对应方差恰为 $s$；这里最初的修正为负，说明局部点之间的排斥使计数方差下降。

</div>

## 第一百三十七章

[返回本章习题](137_stationary_gap_derivatives_spacing_repulsion.md#习题)

<div data-mb-solution="ch137-ex01-answer" data-mb-for="ch137-ex01">

两个间距被均匀选择，故典型间距以各 $1/2$ 的概率取 $1/2$ 或 $3/2$。由长度加权公式，
$$
E_2(s)=\tfrac12(1/2-s)_++\tfrac12(3/2-s)_+=
\begin{cases}1-s,&0\le s\le1/2,\\3/4-s/2,&1/2\le s\le3/2,\\0,&s\ge3/2.\end{cases}
$$
典型间距尾概率在 $0\le s<1/2$ 是一，在 $1/2\le s<3/2$ 是 $1/2$，在 $s\ge3/2$ 是零。它恰等于 $E_2$ 的负右导数；因为该例有原子，两个折点处的双侧导数不存在，与 CUE 的无原子假设不同。

</div>

<div data-mb-solution="ch137-ex02-answer" data-mb-for="ch137-ex02">

在 (136.5) 令 $s=0$，所有正阶积分为零，零阶项为一，所以 $E(0)=1$。在 (137.2) 中仅保留 $r=1$ 项，其符号为负、大小为 $F_1=1$，所以 $E'(0)=-1$。在 (137.3) 中仅可能留下 $r=2$ 项，但 $F_2(0,0)=0$（两个相同的核行），所以 $E''(0)=0$。这些分别表示零长度区间为空的概率一、典型正间距的尾概率在零点为一、相邻间距密度从零开始（后者的非零阶为下一命题给出的二次项）。

</div>

<div data-mb-solution="ch137-ex03-answer" data-mb-for="ch137-ex03">

由积分关系 $E(s)=\mathbb E(D-s)_+$，在连续点取负导数得 $\Pr(D>s)=e^{-s}$，密度为 $e^{-s}$，均值 $\int_0^\infty e^{-s}ds=1$，即率一的指数分布。其密度在零点为一且小于 $s$ 的概率为 $1-e^{-s}=s+O(s^2)$；而正弦核极限的密度为 $(\pi^2/3)s^2+O(s^4)$、累计概率为 $(\pi^2/9)s^3+O(s^5)$。这两个典型间距虽然均值相同，但很短的间距出现的概率阶完全不同。

</div>

<div data-mb-solution="ch137-ex04-answer" data-mb-for="ch137-ex04">

由命题 137.4，$E''(s)=(\pi^2/3)s^2+O(s^4)$，从 $E'(0)=-1$ 积分得 $E'(s)=-1+\pi^2s^3/9+O(s^5)$。再用 $E(0)=1$ 积分，得
$$
E(s)=1-s+\pi^2s^4/36+O(s^6).
$$
空区间的最早修正是正的四次项，正反映出现多个很近谱点的概率受排斥抑制。仅有线性近似在 $s>1$ 甚至会变成负数，不能作为全域概率。完整 $E$ 必须使用级数 (136.5) 或相应行列式，并满足 (136.6)。

</div>

<div data-mb-solution="ch137-ex05-answer" data-mb-for="ch137-ex05">

固定 $N\ge2$，$S_N(s)=\sin(\pi s)/(N\sin(\pi s/N))=1-(\pi^2/6)(1-N^{-2})s^2+O(s^4)$，故 $F_2(0,s)=(\pi^2/3)(1-N^{-2})s^2+O(s^4)$。用中心化频率 $\xi_j=(j-(N-1)/2)/N$，$j=0,\ldots,N-1$ 的 Fourier Gram 向量，向量差平方范数不超过 $s^2N^{-1}\sum_j(2\pi\xi_j)^2=(\pi^2/3)(1-N^{-2})s^2$。因此对 $r\ge3$ 的 Gram 行列式，用一列与其余列相减的估计与命题 137.4 相同，有限求和的误差为 $O(s^5)$（若 $r>N$ 直接为零）。由 (137.3) 的有限公式，典型间距密度 $p_N(s)=(\pi^2/3)(1-N^{-2})s^2+O(s^4)$；当 $N\to\infty$，首项系数趋于 $\pi^2/3$。这里 $N=1$ 有确定间距，不在连续密度论证之内。

</div>

## 第一百三十八章

[返回本章习题](138_cue_rare_close_pair_gram_estimates.md#习题)

<div data-mb-solution="ch138-ex01-answer" data-mb-for="ch138-ex01">

由有限和公式 $\mathbb EJ=(N-1)/2$、$\mathbb EJ^2=(N-1)(2N-1)/6$，得到 $\operatorname{Var}(J/N)=(N^2-1)/(12N^2)$。若 $J'$ 为独立同分布副本，则 $|k_N(u)|^2=\mathbb E\cos(2\pi(J-J')u/N)$（虚部因交换性抵消）。展开余弦给
$$
1-|k_N(u)|^2=\frac{(2\pi)^2u^2}2\,\mathbb E[(J-J')/N]^2+O(u^4)
=\frac{\pi^2}3(1-N^{-2})u^2+O(u^4).
$$
余项常数统一，因为 $|(J-J')/N|\le1$。这与 (138.2) 一致。

</div>

<div data-mb-solution="ch138-ex02-answer" data-mb-for="ch138-ex02">

由 (138.1)、(138.2)，$\mathbb EW_N=N[a_N\epsilon_N^3/3+O(\epsilon_N^5)]$，其中 $a_N\to\pi^2/3$。代入 $\epsilon_N=tN^{-\alpha}$，得 $\mathbb EW_N\sim(\pi^2/9)t^3N^{1-3\alpha}$。所以 $\alpha=1/3$ 是期望维持有限非零量的尺度；更小的 $\alpha$ 使期望发散（仅凭期望不保证高概率出现），更大的 $\alpha$ 使期望趋零，由 Markov 得 $\Pr(W_N\ge1)\le\mathbb EW_N\to0$。即以更窄的短距阈值观察，出现任何符合条件的点对的概率趋零。

</div>

<div data-mb-solution="ch138-ex03-answer" data-mb-for="ch138-ex03">

将两差商写成 $u^{-1}\int_0^u v_N'(x+r)dr$ 和 $w^{-1}\int_0^w v_N'(y+s)ds$，它们的内积等于双积分平均下的导向量内积。后者是 $k_N$ 的二阶导数（至多有一个负号或共轭，不影响绝对值）。因两积分区间上每对点的圆距离至少 $L-2\epsilon>L/2$，引理 138.1 给二阶导数绝对值不超过 $2C_2/L$。对积分平均保持此界。若只用零阶核上界，对两次差作三角不等式，再除以 $uw$ 会给 $O(1/(Luw))$，当两内部间距趋零时失去控制。导数积分形式正好保留差商消去的两个小量。

</div>

<div data-mb-solution="ch138-ex04-answer" data-mb-for="ch138-ex04">

两个共享端点的边组成一个连通三顶点图，因此 $v=3,c=1$，(138.7) 给 $O(N\epsilon^{6})$。取 $\epsilon=tN^{-1/3}$，为 $O(t^6N^{-1})$，趋零。加入一个完全不相交的短边后 $v=5,c=2$，上界为 $O(N^2\epsilon^9)=O(t^9N^{-1})$，同样趋零。一般而言，每添加一个独立的两点分量，$2c-v$ 指数不变；真正压缩概率的是至少一个含三个顶点的连通分量。

</div>

<div data-mb-solution="ch138-ex05-answer" data-mb-for="ch138-ex05">

对固定的一对基点索引 $i<j$，先给 $x_i$ 位置长度 $N$，再给 $x_j$ 在距它小于 $L_N$ 的圆弧内位置长度 $2L_N$，其余 $m-2$ 个坐标各有长度 $N$。故该事件体积至多 $2L_N N^{m-1}$。对 $\binom m2$ 个索引对取并集界，得到 $m(m-1)L_N N^{m-1}$。由定理 138.2 的统一上界，相关函数不超过 $C_m\prod_i u_i^2$，所以积分贡献至多
$$
C_m m(m-1)L_N N^{m-1}\left(\int_0^{\epsilon_N}u^2du\right)^m
=O_{m,t}(L_N/N),
$$
因为 $\epsilon_N^3=t^3/N$。若 $L_N=o(N)$，则趋于零；另一方面选择 $L_N\to\infty$ 保证好区域的核导数衰减，这两个条件可同时满足。

</div>

## 第一百三十九章

[返回本章习题](139_cue_smallest_gaps_poisson_marked_limit.md#习题)

<div data-mb-solution="ch139-ex01-answer" data-mb-for="ch139-ex01">

令 $X_N=N^{1/3}d_{\min,N}$，由 (139.2)，$\Pr(cX_N>s)\to\exp[-(\pi^2/9)(s/c)^3]$。因此欲使指数为 $-s^3$，取 $c=(\pi^2/9)^{1/3}$。原始弧度坐标到展开坐标乘 $N/(2\pi)$，所以原最小角间距应乘 $(\pi^2/9)^{1/3}N^{4/3}/(2\pi)$，而不是仅乘 $N^{1/3}$。两个尺度的差异来自先将平均间距归一为一的步骤。

</div>

<div data-mb-solution="ch139-ex02-answer" data-mb-for="ch139-ex02">

令 $\lambda=\pi^2t^3/9$。前后半圆基点标记窗口互不相交、各有长度比例 $1/2$，所以由定理 139.3 并利用相邻间距替换结论，两计数联合趋于相互独立的 $\operatorname{Pois}(\lambda/2)$ 变量。恰有一个且在前半圆的事件是前半圆计数一、后半圆计数零，极限概率 $e^{-\lambda/2}(\lambda/2)e^{-\lambda/2}=e^{-\lambda}\lambda/2$。若忽略起点只问总数恰一，结果为 $e^{-\lambda}\lambda$。

</div>

<div data-mb-solution="ch139-ex03-answer" data-mb-for="ch139-ex03">

记 $\lambda(u)=\pi^2u^3/9$。最小间距在 $(s,t]$ 的事件等价为大于 $s$ 减去大于 $t$，所以极限概率 $e^{-\lambda(s)}-e^{-\lambda(t)}$。第二小间距大于阈值 $t$，恰等价于相邻间距数在这个阈值内至多为一。由相邻间距数和 $W_N(t)$ 在概率趋一的事件上一致，以及 Poisson 极限，后一个概率趋于 $e^{-\lambda(t)}(1+\lambda(t))$。不必假设各个连续排序间距都独立。

</div>

<div data-mb-solution="ch139-ex04-answer" data-mb-for="ch139-ex04">

$(W_N)_2$ 是有序选择两个不同的合法有向点对，因此不共享端点部分为
$$
\mathbb E\sum_{i,j,k,\ell\ {\rm distinct}}\mathbf1_{\{0<[x_j-x_i]_N\le\epsilon_N\}}\mathbf1_{\{0<[x_\ell-x_k]_N\le\epsilon_N\}}.
$$
按四阶相关函数定义，这恰是对四个坐标的 $\rho_{4,N}$ 乘两个指标后积分；将 $x_i,x_k$ 取成两基点，另外两个点用短顺时针增量表示，得到第 139.1 节的 $I_{2,N}$。四阶相关函数已经计入有序互异标号，在每个无序近点对的两个方向中至多有一个满足短顺时针条件，所以既不除 $2$ 也不除 $2!$。一般 $m$ 时两种同样的计数规则保持不变。

</div>

<div data-mb-solution="ch139-ex05-answer" data-mb-for="ch139-ex05">

取 $\lambda=\pi^2t^3/9$，(139.3) 给两个不交窗口均值分别为 $\lambda$ 与 $(2^3-1)\lambda=7\lambda$。独立 Poisson 变量总和恰为一的概率为 $8\lambda e^{-8\lambda}$，且恰一个在第二窗口的概率为 $7\lambda e^{-8\lambda}$。所以条件概率为 $7/8$。嵌套窗口的总计数分别为 $W(R_1)$ 及 $W(R_1)+W(R_2)$，具有共享的正方差项 $\operatorname{Var}(W(R_1))=\lambda>0$，不能独立。独立的是两个不交的尺寸增量窗口，而非累计窗口。

</div>

## 第一百四十章

[返回本章习题](140_haar_unitary_power_spectrum_independent_blocks.md#习题)

<div data-mb-solution="ch140-ex01-answer" data-mb-for="ch140-ex01">

$11=2\cdot4+3$，因此模四的原下标集合依次为 $\{0,4,8\},\{1,5,9\},\{2,6,10\},\{3,7\}$，块维数为 $3,3,3,2$，得到四个独立 Haar 酉谱的并。若 $m=13$，$11=0\cdot13+11$，前十一类各含一个下标，其余两类为空。由定理 140.1，非空块各是独立的一阶 Haar 酉角，故整个幂谱是十一独立均匀圆周角的未标号配置。

</div>

<div data-mb-solution="ch140-ex02-answer" data-mb-for="ch140-ex02">

$5=1\cdot3+2$，所以块维数为 $2,2,1$。$\widehat g(0)=1,\widehat g(\pm1)=\varepsilon/2$，其余为零，因此 $D_2(g)=1-\varepsilon^2/4$、$D_1(g)=1$。由 (140.3)，
$$
D_5(g(3\cdot))=(1-\varepsilon^2/4)^2.
$$
根据 (140.1)，这等于原五阶 Haar 酉角中计算 $\mathbb E\prod_{i=1}^5(1+\varepsilon\cos(3\theta_i))$。两个二阶块各贡献同一行列式、一阶块贡献一，并非五个原角独立。

</div>

<div data-mb-solution="ch140-ex03-answer" data-mb-for="ch140-ex03">

$f(\theta)=\cos(2\theta)$ 的非零 Fourier 系数为 $\widehat f(\pm2)=1/2$。式 (140.4) 给方差 $2\min(3\cdot2,8)/4=3$。另一方面，$\sum_i\cos(6\theta_i)=\operatorname{Re} P_{8,2}^{(3)}$。由 (140.5)，$\mathbb E|P|^2=6,\mathbb EP^2=0$，而 $\mathbb EP=0$；故实部方差是 $\tfrac12\mathbb E|P|^2+\tfrac12\operatorname{Re}\mathbb EP^2=3$。两种计算一致。

</div>

<div data-mb-solution="ch140-ex04-answer" data-mb-for="ch140-ex04">

当 $N$ 足够大，$m_Nk<N$（$k=1,2$），所以归一化分母分别为 $\sqrt{m_N}\sim N^{1/4}$ 和 $\sqrt{2m_N}\sim\sqrt2N^{1/4}$。独立非空块数为 $B_N=m_N\sim\sqrt N$。在任意实线性组合中，被归一化的每块实变量的四阶矩由 (140.6) 统一界定为 $O(B_N^{-2})$，对全部块求和是 $O(B_N^{-1})\to0$；总方差由精确二阶公式已固定为 (非零组合时) 正常数。因此 Lyapunov 条件只要求这一四阶总量趋零，不需要知道各个小块的四阶矩是否达到稳定的精确极限。

</div>

<div data-mb-solution="ch140-ex05-answer" data-mb-for="ch140-ex05">

在独立均匀谱的表示中，令每个点在 $A,B$ 的两个指标为 $I_{i,A},I_{i,B}$。对不同 $i$ 两指标独立，协方差为零；同一个点不能同时落在互不相交的两弧，故 $\operatorname{Cov}(I_{i,A},I_{i,B})=0-p_Ap_B=-p_Ap_B$。求和得两计数的协方差为 $-Np_Ap_B$。除非某个弧长度为零，否则不独立，这是固定总点数下的多项分布计数，而非独立 Poisson 计数。下一章的局部 Poisson 极限另有窗口大小和块强度渐近条件。

</div>

## 第一百四十一章

[返回本章习题](141_cue_power_spectra_local_poisson_crossover.md#习题)

<div data-mb-solution="ch141-ex01-answer" data-mb-for="ch141-ex01">

由 (141.3)，空区间概率极限是 $E(s/2)^2$，方差极限为 $2\operatorname{Var}(X_{s/2})$。第 136.5 题给 $\operatorname{Var}(X_u)=u-u^2+\pi^2u^4/18+O(u^6)$，代入 $u=s/2$ 得
$$
V_2(s)=s-s^2/2+\pi^2s^4/144+O(s^6).
$$
和原单块的 $s-s^2+\pi^2s^4/18+O(s^6)$ 比较，短窗口的计数方差减少得更慢，因为不同块点之间不发生排斥。

</div>

<div data-mb-solution="ch141-ex02-answer" data-mb-for="ch141-ex02">

由 $S(0)=1$，(141.4) 在 $x=y$ 的连续延拓为 $1-1/3=2/3$。由 $E(0)=1,E'(0)=-1,E''(0)=0$，(141.7) 在零点的值也是 $(3-1)/3=2/3$。二阶相关函数记录任意两个不同谱点，而典型间距密度要求两个谱点相邻，二者在正间距时通常不同。在间距趋零的极限，两谱点之间再出现一个点的影响趋小；本题的相等是两个分别严格导出的公式在零点的值，并不是把整个间距密度等同于二阶相关函数。

</div>

<div data-mb-solution="ch141-ex03-answer" data-mb-for="ch141-ex03">

由定理 141.2，两区域计数趋于相互独立的 $\operatorname{Pois}(2)$ 变量。因此同时为空的概率极限为 $e^{-2}\cdot e^{-2}=e^{-4}$。总窗口长度 $L=4$，根据 (141.6)，存在某块提供至少两个窗口点的概率，利用并集界及 $\mathbf1_{\{Z_a\ge2\}}\le(Z_a)_2/2$，至多为
$$
\frac12\sum_a\mathbb E(Z_a)_2\le8\max_a\rho_a\le8(1/\lfloor\log N\rfloor+1/N),
$$
趋于零。窗口位置只要互不相交且维持固定有限坐标段即可，具体距离不影响这个上界。

</div>

<div data-mb-solution="ch141-ex04-answer" data-mb-for="ch141-ex04">

因为总展开圆长为 $N$，一个独立均匀点不落在长度 $s$ 的区间的概率为 $1-s/N$（$0<s<N$）。所以 $E_{N,m}(s)=(1-s/N)^N$，这也等于 (141.2) 中 $N$ 个一阶块 $E_1(s/N)$ 的乘积。由长度加权关系，$D_{N,m}$ 的尾概率在 $0<s<N$ 为 $-E_{N,m}'(s)=(1-s/N)^{N-1}$（$s\ge N$ 时为零）。两函数在固定 $s$ 下都趋于 $e^{-s}$，因此空区间概率趋于 Poisson 空区间概率，而典型间距趋于率一的指数分布，符合推论 141.3。

</div>

<div data-mb-solution="ch141-ex05-answer" data-mb-for="ch141-ex05">

由 $E(0)=1,E'(0)=-1$，有 $E(s/m)=1-s/m+o(1/m)$，对足够大的 $m$ 该值严格正。取对数并乘 $m$，得 $m\log E(s/m)=-s+o(1)$，再取指数即 $E(s/m)^m\to e^{-s}$。这一证明先使用第 141.1 节对固定 $m$ 的 $N\to\infty$ 极限结果，再用 $m\to\infty$，因此只涉及迭代极限。它本身不给任意 $m=m_N\to\infty$ 的联合增长下误差控制。定理 141.2 用 $\max_a\rho_a\le1/m_N+1/N$ 控制所有块的二阶稀少事件及特征函数展开，因此直接在增长幂次情形成立，并且给出所有固定不交窗口的联合独立 Poisson 极限。

</div>

## 第一百四十二章

[返回本章习题](142_haar_special_orthogonal_angles_weyl_trigonometric_kernels.md#习题)

<div data-mb-solution="ch142-ex01-answer" data-mb-for="ch142-ex01">

将平面识别为复直线，混合块 $Y$ 写为 $Y(z)=az+b\bar z$。于是 $R(\theta_i)YR(-\theta_j)(z)=ae^{i(\theta_i-\theta_j)}z+be^{i(\theta_i+\theta_j)}\bar z$，即两个相位分别对应角差与角和。二维旋转角 $h$ 的 Jacobian 因子 $\det(I-R(h))=2(1-\cos h)=4\sin^2(h/2)$。两者乘积为
$$
16\sin^2((\theta_i-\theta_j)/2)\sin^2((\theta_i+\theta_j)/2)
=4(\cos\theta_i-\cos\theta_j)^2,
$$
其中使用 $\cos a-\cos b=-2\sin((a+b)/2)\sin((a-b)/2)$。因前面的四是与角度无关的常数，所以在归一化密度中可吸收进常数。

</div>

<div data-mb-solution="ch142-ex02-answer" data-mb-for="ch142-ex02">

$n=1$ 时 Vandermonde 为空积一。偶维 $SO(2)$ 的正角度密度为 $1/\pi$；奇维 $SO(3)$ 的随机正角度密度为 $(1-\cos\theta)/\pi$，因为 $\int_0^\pi(1-\cos\theta)d\theta=\pi$。所以前者的余弦期望为零，后者为
$$
\frac1\pi\int_0^\pi\cos\theta(1-\cos\theta)d\theta=-1/2.
$$
$SO(3)$ 永远有一个实特征值 $+1$，其角度是确定的零，不是随机旋转平面的正角度；它在 Haar 体积中通过平面与固定轴的混合方向贡献 $1-\cos\theta$，但不另作为随机变量出现在密度中。

</div>

<div data-mb-solution="ch142-ex03-answer" data-mb-for="ch142-ex03">

此处 $n=2$，$K_2^+(\theta,\varphi)=1+2\cos\theta\cos\varphi$。令 $a=\cos\theta,b=\cos\varphi$，二阶相关函数为
$$
(1+2a^2)(1+2b^2)-(1+2ab)^2=2(a-b)^2.
$$
除以 $2!$，得到两个均匀重标号正角度的联合密度 $(a-b)^2$（相对于 $d\theta\,d\varphi/\pi^2$），与 (142.1) 的 Vandermonde 平方吻合。直接积分也可核对其归一化为 $\int a^2+\int b^2-2(\int a)(\int b)=1/2+1/2=1$，其中积分对相应均匀角度测度。

</div>

<div data-mb-solution="ch142-ex04-answer" data-mb-for="ch142-ex04">

对两个函数乘积使用恒等式
$$
2\sin((j+1/2)\theta)\sin((k+1/2)\theta)=\cos((j-k)\theta)-\cos((j+k+1)\theta).
$$
若 $j\ne k$，两项都是非零整数频率，积分 $\int_0^\pi\cos(\ell\theta)d\theta/\pi=0$，故正交。若 $j=k$，第一项是常数一，第二项是正整数频率 $2j+1$，积分为一。因此带系数 $\sqrt2$ 的函数各自范数平方都为一。

</div>

<div data-mb-solution="ch142-ex05-answer" data-mb-for="ch142-ex05">

在偶维，所有 $\cos(j\cdot0)=1$、$\cos(j\pi)=(-1)^j$，平方均为一，故两个端点的连续对角强度都是 $1+2(n-1)=2n-1$。在奇维，$\sin((j+1/2)\cdot0)=0$，而 $\sin((j+1/2)\pi)=(-1)^j$；故零端的强度为零、$\pi$ 端为 $2n$。奇维固定特征值是 $+1$，对应零端，并不是该随机正角强度的一部分；奇维的一般位置不含 $-1$，偶维的一般位置两个实端点都没有固定特征值。

</div>

## 第一百四十三章

[返回本章习题](143_haar_so_microscopic_reflected_sine_edges.md#习题)

<div data-mb-solution="ch143-ex01-answer" data-mb-for="ch143-ex01">

由 (143.5)，对任意有限坐标和实或复系数，核矩阵二次型分别等于 $2\int_0^1|\sum_i c_i\cos(\pi t x_i)|^2dt$、$2\int_0^1|\sum_i c_i\sin(\pi t x_i)|^2dt$，皆非负，所以二者是正半定核。对角线为 $1+S(2x)$ 和 $1-S(2x)$，在 $x=0$ 分别为二和零；由于 $S(2x)\to0$，当 $x\to\infty$ 两者对角强度均趋于一。这符合远离端点时所恢复的单位强度普通正弦核。

</div>

<div data-mb-solution="ch143-ex02-answer" data-mb-for="ch143-ex02">

对于整数 $j$，
$$
\sin((j+1/2)(\pi-\pi x/n))=(-1)^j\cos((j+1/2)\pi x/n).
$$
故乘上 $y$ 的对应函数后相位符号抵消，展开核为 $\frac2n\sum_{j=0}^{n-1}\cos((j+1/2)\pi x/n)\cos((j+1/2)\pi y/n)$。令 $n\to\infty$，这是 $2\int_0^1\cos(\pi t x)\cos(\pi t y)dt=S(x-y)+S(x+y)=H_+(x,y)$ 的 Riemann 和。零端原本使用正弦积，对应反射相减，但在另一端半整数相位改变了这一选择。

</div>

<div data-mb-solution="ch143-ex03-answer" data-mb-for="ch143-ex03">

使用 $S(2x)=1-(2\pi^2/3)x^2+O(x^4)$，均值由 (143.7) 积分得到
$$
\mathbb E X_{+,s}=2s-(2\pi^2/9)s^3+O(s^5),\quad
\mathbb E X_{-,s}=(2\pi^2/9)s^3+O(s^5).
$$
两个窗口均值之比 $\mathbb E X_{+,s}/\mathbb E X_{-,s}$ 的首阶为 $9/(\pi^2s^2)$，而反向之比的首阶为 $\pi^2s^2/9$。这一比较绝不包括奇维固定特征值，因为它若被计入将额外增加一个确定计数。

</div>

<div data-mb-solution="ch143-ex04-answer" data-mb-for="ch143-ex04">

奇维零端的核为 $H_-$、$\pi$ 端为 $H_+$。定理 143.4 给固定 $s$ 下两端极限独立，所以两窗口各有至少一个随机正角度的极限概率为命题 143.3 的两概率乘积：
$$
\left(\frac{2\pi^2}9s^3+O(s^5)\right)\left(2s+O(s^2)\right)
=\frac{4\pi^2}9s^4+O(s^5).
$$
固定实特征值 $+1$ 对应角度零，不计入这两个随机正角度窗口，且零端窗口是向内的开区间。如果改问包括固定点的闭区间是否非空，则零端必非空，只余另一端非空概率的线性阶；两种问题不能混同。

</div>

<div data-mb-solution="ch143-ex05-answer" data-mb-for="ch143-ex05">

跨端点时 $\theta-\varphi=-\pi+O(1/n)$、$\theta+\varphi=\pi+O(1/n)$，所以两种积化和差产生的余弦和均由几何级数界 $2/|1-e^{ih}|$ 统一控制。归一化除以 $n$ 得 $O(1/n)$，常数可取为有界局部坐标上对整个范围有效。两个窗口不交，计数协方差由二阶相关公式减去一阶强度乘积得到
$$
\operatorname{Cov}(X_{n,0},X_{n,\pi})=-\int_0^s\int_0^t\left|n^{-1}K_n^\pm(\pi x/n,\pi-\pi y/n)\right|^2dy\,dx.
$$
被积函数非负而有 $O(n^{-2})$ 的一致界，故协方差非正且绝对值 $O_{s,t}(n^{-2})$。这直接给二阶不相关的速度；联合独立的强结论仍需正文中的整个生成函数收敛，不仅是协方差趋零。

</div>

## 第一百四十四章

[返回本章习题](144_haar_symplectic_negative_orthogonal_angle_laws.md#习题)

<div data-mb-solution="ch144-ex01-answer" data-mb-for="ch144-ex01">

单位四元数构成 $S^3$，左乘一个单位四元数是实四维正交变换，所以 $S^3$ 上归一化球面体积具有左不变性，等于 $Sp(1)$ 的 Haar 概率。参数 $(\theta,\mathbf u)$ 中，$\theta$ 方向速度一，而单位纯虚球面 $S^2$ 上的两个切向方向各乘 $\sin\theta$；两类方向正交，因此球面体积的因子为 $\sin^2\theta\,d\theta d\mathrm{vol}_{S^2}$。积分掉 $\mathbf u$ 后，以 $\int_0^\pi\sin^2\theta d\theta=\pi/2$ 归一化，得到密度 $(2/\pi)\sin^2\theta$，正是 (144.1) 在 $n=1$ 的情形。

</div>

<div data-mb-solution="ch144-ex02-answer" data-mb-for="ch144-ex02">

由定理 144.2，随机正角度密度与 $Sp(1)$ 相同，即 $(2/\pi)\sin^2\theta$。完整谱为 $1,-1,e^{i\theta},e^{-i\theta}$。取 $X=\cos\theta$，由 $\theta\mapsto\pi-\theta$ 对称性有 $\mathbb EX=0$；又
$$
\mathbb E X^2=\frac2\pi\int_0^\pi\sin^2\theta\cos^2\theta d\theta
=\frac1{2\pi}\int_0^\pi\sin^2(2\theta)d\theta=\frac14.
$$
故方差为 $1/4$，与单位四元数均匀球面上任一实坐标的方差相同。额外固定的两点不是独立随机值，也不改变这一随机正角度的密度。

</div>

<div data-mb-solution="ch144-ex03-answer" data-mb-for="ch144-ex03">

两个基函数为 $\psi_1(\theta)=\sqrt2\sin\theta$、$\psi_2(\theta)=2\sqrt2\sin\theta\cos\theta$，故两个点的函数矩阵行列式为 $4\sin\theta\sin\varphi(\cos\varphi-\cos\theta)$。平方即二阶相关函数
$$
16\sin^2\theta\sin^2\varphi(\cos\varphi-\cos\theta)^2.
$$
除以 $2!$ 得关于 $d\lambda(\theta)d\lambda(\varphi)$ 的对称联合密度，即常数八乘上述角依赖因子（不含十六）。两个基函数正交归一保障该密度积分为一；换为 Lebesgue 测度再除 $\pi^2$。这核对了 (144.1) 的归一化。

</div>

<div data-mb-solution="ch144-ex04-answer" data-mb-for="ch144-ex04">

紧辛群的两个端点均为反射相减型，且两个局部窗口计数在维数趋于无穷时独立。根据 (143.8)，固定 $s$ 的极限两端非空联合概率在 $s\downarrow0$ 时为
$$
\left(\frac{2\pi^2}{9}s^3+O(s^5)\right)^2=\frac{4\pi^4}{81}s^6+O(s^8).
$$
这是两个分别受到端点排斥的稀少事件的概率乘积。注意采用的是先维数、再窗口大小的迭代极限，不能自动变成任意 $s=s_n$ 同时缩小的误差断言。

</div>

<div data-mb-solution="ch144-ex05-answer" data-mb-for="ch144-ex05">

在奇数维，$\det(-I)=-1$，故 $Q\mapsto -Q$ 是 $O^-(2n+1)$ 到 $SO(2n+1)$ 的双射，并且是乘固定正交矩阵的平移，保持归一化 Haar 分量概率。因此 $-Q$ 为 Haar $SO(2n+1)$。它的固定谱点 $+1$ 对应原 $Q$ 的固定谱点 $-1$；若 $-Q$ 的一对谱为 $e^{\pm i\theta}$，则 $Q$ 的相应正角度是 $\pi-\theta$。这样原 $Q$ 的零端对应 $SO(2n+1)$ 的 $\pi$ 端，为 $H_+$；其 $\pi$ 端对应 $SO(2n+1)$ 的零端，为 $H_-$。奇数负分量只有一个固定实谱点，故交换两种端点类型，并不构成双端相减的紧辛群模型。

</div>

## 第一百四十五章

[返回本章习题](145_classical_compact_group_characteristic_polynomial_moments.md#习题)

<div data-mb-solution="ch145-ex01-answer" data-mb-for="ch145-ex01">

$n=1$，$C_Q(z)=z^2-2zX+1$，其中 $X=\cos\theta$。由第 144.2 题或直接积分，$\mathbb EX=0,\mathbb EX^2=1/4$。于是 $\mathbb EC_Q(z)=z^2+1$，在 $z=1$ 有 $C_Q(1)=2-2X$，二阶矩为 $4-8\mathbb EX+4\mathbb EX^2=5$。表 (145.3) 给 $1+z^2$；(145.5) 的相减型在 $n=1$ 给 $(2\cdot3\cdot5)/6=5$，均与独立计算吻合。

</div>

<div data-mb-solution="ch145-ex02-answer" data-mb-for="ch145-ex02">

偶维没有强制固定因子，$C_Q(1)=\widetilde C_Q(1)=\det(I-Q)$。按 (145.5)，均值为二，二阶矩为 $2(2n+1)=4n+2$。所以方差为 $4n+2-2^2=4n-2$。两者的大 $n$ 首阶都为 $4n$，尽管一阶矩没有随 $n$ 增长。这个结果是在本书的 Haar 概率标准下的精确矩，而非对实际每个矩阵的点值进行上界估计。

</div>

<div data-mb-solution="ch145-ex03-answer" data-mb-for="ch145-ex03">

因 $C_Q(z)=(z-1)\widetilde C_Q(z)$，在 $z=1$ 完整多项式恒为零，期望也是零。导数满足 $C_Q'(1)=\widetilde C_Q(1)$。由奇维的 (145.5)，其期望为 $2n+1$，方差为
$$
\frac{(n+1)(2n+1)(2n+3)}3-(2n+1)^2
=\frac{n(2n-1)(2n+1)}3.
$$
这说明固定零点和随机导数有本质区别。固定零点来自确定的实特征值，而导数保留其他随机共轭对的全部乘积。

</div>

<div data-mb-solution="ch145-ex04-answer" data-mb-for="ch145-ex04">

负正交分量有 $C_Q(z)=(z^2-1)\widetilde C_Q(z)$，所以 $C_Q'(1)=2\widetilde C_Q(1)$。利用相减型的矩表 (145.5)，
$$
\mathbb E C_Q'(1)=2(n+1),\qquad
\mathbb E[C_Q'(1)^2]=\frac{4(n+1)(n+2)(2n+3)}6.
$$
乘二后平方须乘四。$C_Q(1)$ 恒为零，均值、方差及所有正阶矩都为零，所求非零矩完全属于去掉固定因子后的导数，而不是原多项式在 $1$ 的值。

</div>

<div data-mb-solution="ch145-ex05-answer" data-mb-for="ch145-ex05">

两个模型均无固定实谱点，故用 (145.4) 的 $z=1,w=-1$。由于 $T_j(-1)=(-1)^j$，偶维归一化核求和是 $1+2\sum_{j=1}^n(-1)^j=(-1)^n$，前因子为 $4^n(-1)^nh_n=2(-1)^n$，结果为二。对于 $Sp(n)$，$U_j(1)=j+1,U_j(-1)=(-1)^j(j+1)$，相应前因子为 $(-1)^n$，所以
$$
\mathbb E[C_Q(1)C_Q(-1)]=(-1)^n\sum_{j=0}^n(-1)^j(j+1)^2=\frac{(n+1)(n+2)}2.
$$
最后一步可对项数作归纳：添加第 $n+1$ 个平方项时，前一项和与该项符号相反，恰得到带符号三角数。偶维混合矩恒为二、紧辛群则按 $n^2/2$ 增长，均由全局特征多项式的核关联给出，不能从固定两端短窗口的渐近独立直接推出（这些多项式使用全部谱点）。

</div>

## 第一百四十六章

[返回本章习题](146_jacobi_selberg_normalization_rodrigues_moments.md#习题)

<div data-mb-solution="ch146-ex01-answer" data-mb-for="ch146-ex01">

直接微分 $t^{1+\alpha}(1-t)^{1+\beta}$ 并除以 $w$，得 $R_1(t)=(1+\alpha)(1-t)-(1+\beta)t=(1+\alpha)-(2+\alpha+\beta)t$。故 $L_1=2+\alpha+\beta>0$，$p_1(t)=t-(1+\alpha)/(2+\alpha+\beta)$。由 Beta 递推 $B(\alpha+2,\beta+1)/B(\alpha+1,\beta+1)=(\alpha+1)/(\alpha+\beta+2)$，是原权下变量 $t$ 的归一化均值，代入上述 $p_1$，可见 $\int p_1w=0$。

</div>

<div data-mb-solution="ch146-ex02-answer" data-mb-for="ch146-ex02">

当权为一，$R_2=d^2[t^2(1-t)^2]/dt^2=2-12t+12t^2$，而 $L_2=4\cdot3=12$，故首一多项式为 $p_2=t^2-t+1/6$。直接平方积分得
$$
\int_0^1(t^4-2t^3+\tfrac43t^2-\tfrac13t+\tfrac1{36})dt=\frac1{180}.
$$
公式 (146.2) 给 $h_2=(2/12)B(3,3)=(1/6)(1/30)=1/180$，一致。

</div>

<div data-mb-solution="ch146-ex03-answer" data-mb-for="ch146-ex03">

此时 $Z_2=\int_0^1\int_0^1(t_1-t_2)^2dt_1dt_2=2/3-2(1/2)^2=1/6$。代入 (146.3)，$j=0$ 因子为 $\Gamma(1)^2\Gamma(2)/\Gamma(3)=1/2$，$j=1$ 因子为 $\Gamma(2)^2\Gamma(3)/\Gamma(4)=1/3$，相乘 $1/6$。因密度对称且对角线零测，有序开室 $t_1<t_2$ 上的积分为无序立方体积分的一半，即 $1/12$；若以该有序区间为参考测度，则归一化常数应相应改变。

</div>

<div data-mb-solution="ch146-ex04-answer" data-mb-for="ch146-ex04">

在 (146.4) 取 $s=1,r=0$，Gamma 递推 $\Gamma(x+1)=x\Gamma(x)$ 得
$$
\mathbb ED_0=\prod_{j=0}^{n-1}\frac{j+\alpha+1}{n+j+\alpha+\beta+1}.
$$
相似地取 $s=0,r=1$，$\mathbb ED_1=\prod_{j=0}^{n-1}(j+\beta+1)/(n+j+\alpha+\beta+1)$。两者在参数交换下互换。在 $n=2$、权为一时均为 $1\cdot2/(3\cdot4)=1/6$。直接积分，$\int\int t_1t_2(t_1-t_2)^2dt_1dt_2=2(1/4)(1/2)-2(1/3)^2=1/36$，除以第 146.3 题的 $Z_2=1/6$ 得 $1/6$，$D_1$ 由 $t\mapsto1-t$ 对称性相同。

</div>

<div data-mb-solution="ch146-ex05-answer" data-mb-for="ch146-ex05">

第一组指数 $s=r=-1/2$ 给更新左端参数 $-1/2-1/2=-1$，达到不可积边界，所以该矩无限（右端参数为零不能抵消左端的局部发散）。第二组 $s=-1/4,r=-1$ 给新参数 $-3/4,-1/2$，都严格大于负一，矩有限。$n=1$ 时配分函数就是 Beta 积分，所以该矩为 $B(1/4,1/2)/B(1/2,3/2)$。这里用原参数加幂后的指数再加一作为 Beta 函数参数，不能直接使用幂指数本身。

</div>

## 第一百四十七章

[返回本章习题](147_classical_compact_group_endpoint_mellin_growth.md#习题)

<div data-mb-solution="ch147-ex01-answer" data-mb-for="ch147-ex01">

由 $t=(1-\cos\theta)/2$，有 $d\theta=dt/\sqrt{t(1-t)}$。因此偶维原角度权为常数，给 Jacobi 参数 $\alpha=\beta=-1/2$；奇维角度权额外乘 $1-\cos\theta=2t$，给 $\alpha=1/2,\beta=-1/2$；紧辛群及负偶维正交分量角度权乘 $\sin^2\theta=4t(1-t)$，给 $\alpha=\beta=1/2$。Vandermonde 每个余弦差通过 $\cos\theta=1-2t$ 变为 $-2$ 倍的 $t$ 差，总体常数被归一化吸收。固定实谱点在去根多项式的定义中已经分离，不能再作为 Jacobi 积分中的额外坐标；它们造成的 Haar 权变化已经体现在这些端点参数中。

</div>

<div data-mb-solution="ch147-ex02-answer" data-mb-for="ch147-ex02">

偶维特殊正交群的 $\alpha=\beta=-1/2$，左端指数 $-1$ 不满足 $s>-1/2$，故 $\mathbb E H_0^{-1}=\infty$。双端指数 $s=r=-1/2$ 同样在两个不可积阈值上，亦无限。紧辛群 $\alpha=\beta=1/2$，两个矩的指数都严格大于 $-3/2$，故均有限。第一个 $s=-1,r=0$ 在 (147.3) 给 $\alpha s+s^2/2=0$，幂阶零；第二个每端 $(-1/2)(1/2)+(-1/2)^2/2=-1/8$，相加指数为 $-1/4$。它们的首常数严格正，且幂阶零不意味着有限样本的矩恒为一。

</div>

<div data-mb-solution="ch147-ex03-answer" data-mb-for="ch147-ex03">

左端 $s=1,r=0$ 的幂阶是 $\alpha+1/2=1$；右端 $s=0,r=1$ 是 $\beta+1/2=0$。由 (145.3)，$\mathbb EC_Q(z)=z^{2n+1}-1$，而 $C_Q(z)=(z-1)\widetilde C_Q(z)$。多项式相除得 $\mathbb E\widetilde C_Q(z)=\sum_{j=0}^{2n}z^j$，所以 $z=1$ 给 $\mathbb EH_0=2n+1$，$z=-1$ 给交错和 $\mathbb EH_1=1$。首阶确实分别为 $2n$ 和一，与幂阶计算一致。

</div>

<div data-mb-solution="ch147-ex04-answer" data-mb-for="ch147-ex04">

辛群两参数均为 $1/2$。取 $s=r=t>-3/2$，总幂阶为 $2(t/2+t^2/2)=t+t^2$。当 $t=1$，第 145.5 题的精确值是 $(n+1)(n+2)/2$，所以常数为 $1/2$。而若直接相乘单点矩，其首常数为一，不能得到双端常数。定理 147.3 只控制中心化后除以 $\sqrt{\log n}$ 的对数变量的固定尺度联合弱极限；原 $H_0H_1$ 的一阶矩对应尺度化对数上的指数参数随 $n$ 增大，涉及更远的尾部与 $O(1)$ 累积量，超出该弱极限的直接结论。常数需要精确矩（如 (147.4)）来获得。

</div>

<div data-mb-solution="ch147-ex05-answer" data-mb-for="ch147-ex05">

由 (147.7) 的联合极限及连续映射定理，两个端点对数的差减去 $(\alpha-\beta)\log n$，再除以 $\sqrt{2\log n}$，趋于 $(Z_0-Z_1)/\sqrt2\sim\mathcal N(0,1)$。和减去 $(\alpha+\beta)\log n$ 再除以同一个 $\sqrt{2\log n}$，趋于 $(Z_0+Z_1)/\sqrt2\sim\mathcal N(0,1)$。这两个极限是联合高斯线性组合，协方差为 $(1-1)/2=0$，故相互独立。这个结论不声称有限 $n$ 的差、和已经独立。

</div>

## 第一百四十八章

[返回本章习题](148_jacobi_mehler_heine_bessel_hard_edge_kernel.md#习题)

<div data-mb-solution="ch148-ex01-answer" data-mb-for="ch148-ex01">

$j=1$ 时，(148.1) 的前因子为 $\alpha+1$，有限级数是 $1-(\alpha+\beta+2)t/(\alpha+1)$。因此 $Q_1(t)=(\alpha+1)-(\alpha+\beta+2)t$，与第 146.1 题的 $R_1$ 完全相同。由于 $Q_1''=0$、$Q_1'=-(\alpha+\beta+2)$，直接代入 $\mathcal L$ 得 $\mathcal L Q_1=-(\alpha+\beta+2)[\alpha+1-(\alpha+\beta+2)t]=-(\alpha+\beta+2)Q_1$，恰是 $-j(j+\alpha+\beta+1)$ 在 $j=1$ 的本征值。

</div>

<div data-mb-solution="ch148-ex02-answer" data-mb-for="ch148-ex02">

权均匀时 $H_j=\Gamma(j+1)^2/[(2j+1)\Gamma(j+1)^2]=1/(2j+1)$，$H_0=1$ 也符合。式 (148.3) 给 $G_0(x)=\sum_{k\ge0}(-x/4)^k/(k!)^2=J_0(\sqrt x)$，尤其 $G_0(0)=1$。代入 (148.6) 得 $\overline{\mathcal B}_0(0,0)=(2/4)\int_0^1v\,dv=1/4$。有限核上 $Q_j(0)=1$，故在 $x=y=0$ 的展开核为 $\mathcal K_n(0,0)=(4n^2)^{-1}\sum_{j=0}^{n-1}(2j+1)=1/4$，已经等于极限值。这里权因子为一，实际核与加权核没有区别。

</div>

<div data-mb-solution="ch148-ex03-answer" data-mb-for="ch148-ex03">

在 $\alpha=-3/4$ 时，低次项的估计是 $C_L(\delta+1/n)^{2\alpha+2}=C_L(\delta+1/n)^{1/2}$，故先取 $n\to\infty$ 再令 $\delta\downarrow0$，误差按平方根尺度控制。该端点实际核对角线的首项为正比例的 $x^{-3/4}$，会在零点发散，不能用一个对零端所有 $x$ 同时成立的一致常数界替代 $C_Lx^{-3/4}$。需要保留这个奇异性，才能正确描述密度；另一方面 $\int_0^Lx^{-3/4}dx$ 有限，故它仍足够用于计数及空区间的逐项积分支配。

</div>

<div data-mb-solution="ch148-ex04-answer" data-mb-for="ch148-ex04">

由 $G_\alpha(0)=\Gamma(\alpha+1)^{-1}$，(148.6) 给
$$
\overline{\mathcal B}_\alpha(0,0)=\frac2{4^{\alpha+1}\Gamma(\alpha+1)^2}\int_0^1v^{2\alpha+1}dv
=\frac1{4^{\alpha+1}(\alpha+1)\Gamma(\alpha+1)^2}.
$$
因为 $G_\alpha$ 在零点附近解析，其相对首项误差为 $O(x)$，积分中的 $v^{2\alpha+1}$ 可积且 $v^2x\le x$，故 $\mathcal B_\alpha(x,x)=x^\alpha\overline{\mathcal B}_\alpha(x,x)$ 的首项是上述常数乘 $x^\alpha$，相对误差 $O(x)$。$\alpha$ 负、零、正分别对应发散、有限正值、消失的强度。

</div>

<div data-mb-solution="ch148-ex05-answer" data-mb-for="ch148-ex05">

由 (148.7)，对任意有限正点 $x_i$ 及复系数 $c_i$，相应核二次型为 $\frac14\int_0^1|\sum_i c_i J_\alpha(\sqrt{ux_i})|^2du\ge0$。$\alpha>-1$ 保证每个函数的平方在 $u=0$ 可积，故得到合法的 Gram 表示。对角积分根据上一题首项取积，得到
$$
\int_0^s\mathcal B_\alpha(x,x)dx\sim\frac{s^{\alpha+1}}{4^{\alpha+1}(\alpha+1)^2\Gamma(\alpha+1)^2}.
$$
正是 $\alpha>-1$ 使 $x^\alpha$ 在零端可积，并且幂级数中使用的 Gamma 参数均正。本章不把这一公式直接推广到参数阈值外的非可积情形。

</div>

## 第一百四十九章

[返回本章习题](149_jacobi_bessel_hard_edge_counts_two_end_limits.md#习题)

<div data-mb-solution="ch149-ex01-answer" data-mb-for="ch149-ex01">

在均匀端权中，要求所有根落入 $[s/(4n^2),1]$，等比例换元把 $n$ 个 Lebesgue 因子和 $n(n-1)$ 个差值幂全部提出，概率为 $(1-s/(4n^2))^{n^2}$（在阈值超出区间时为零）。对固定 $s$ 取极限，得到 $E_0(s)=e^{-s/4}$。由 Taylor 展开，非空概率 $1-E_0(s)=s/4+O(s^2)$。而 (149.2) 在 $\alpha=0$ 的首常数 $1/[4\cdot1^2\Gamma(1)^2]=1/4$，一致。

</div>

<div data-mb-solution="ch149-ex02-answer" data-mb-for="ch149-ex02">

在 $\alpha=-1/2$ 时，(149.2) 的常数为 $1/[2(1/2)^2\Gamma(1/2)^2]=2/\pi$，幂阶 $s^{1/2}$；在 $\alpha=1/2$ 时，常数为 $1/[8(3/2)^2\Gamma(3/2)^2]=2/(9\pi)$，幂阶 $s^{3/2}$。代入角度局部坐标对应的 $s=\pi^2u^2$，第一个首项为 $2u$，第二个为 $(2\pi^2/9)u^3$。这分别与第 143 章反射相加、反射相减端点窗口的线性及三次非空概率首项一致。原余弦变量的平方尺度换成了角度的一次尺度，幂指数因而加倍。

</div>

<div data-mb-solution="ch149-ex03-answer" data-mb-for="ch149-ex03">

均匀端权下所有根落在 $[s/(4n^2),1-t/(4n^2)]$ 的概率由第 37 章给 $(1-(s+t)/(4n^2))^{n^2}$（固定 $s,t$ 时充分大 $n$ 区间非空）。取极限后为 $e^{-(s+t)/4}=e^{-s/4}e^{-t/4}$。由第 149.1 题，每个边际 Bessel 尾函数恰为 $E_0(u)=e^{-u/4}$，因此得到两个边际尾函数的乘积，严格核对 (149.5) 在该情形的常数与尺度。

</div>

<div data-mb-solution="ch149-ex04-answer" data-mb-for="ch149-ex04">

在充分大 $n$ 时两个原窗口不交。二阶相关函数减去一阶强度的乘积，等于核模平方的负值；换为两端局部坐标后
$$
\operatorname{Cov}(N_n^{(0)}(s),N_n^{(1)}(t))=-\int_0^s\int_0^t\big|(4n^2)^{-1}K_n(x/(4n^2),1-y/(4n^2))\big|^2dy\,dx.
$$
由 (149.3)，被积函数不超过 $C_{s,t}^2 n^{-2}x^\alpha y^\beta$，所以协方差非正且绝对值至多 $C_{s,t}^2 n^{-2}s^{\alpha+1}t^{\beta+1}/[(\alpha+1)(\beta+1)]$。尽管端点参数可负，两个指数严格大于负一保证相应积分都有限。这给出协方差衰减速度；联合独立仍需定理 149.4 的整个生成函数论证。

</div>

<div data-mb-solution="ch149-ex05-answer" data-mb-for="ch149-ex05">

对每个固定 $s$，由定理 149.4 的联合计数极限，两端都非空的概率趋于 $(1-E_\alpha(s))(1-E_\beta(s))$。再由 (149.2) 的各自首项，其在 $s\downarrow0$ 的首项为
$$
\frac{s^{\alpha+\beta+2}}{4^{\alpha+\beta+2}(\alpha+1)^2(\beta+1)^2\Gamma(\alpha+1)^2\Gamma(\beta+1)^2}.
$$
其中两个正的常数相乘，而余项为 $o(s^{\alpha+\beta+2})$，因为 $\alpha+1,\beta+1>0$。在每个有限 $n$ 下两个窗口仍来自同一个 Jacobi 谱，且由总粒子数及核交叉项相互联系；所述乘积极限需要先取高维极限，不能作为有限样本的独立性假设，也不能在没有一致误差控制时交换两个极限。

</div>

## 第一百五十章

[返回本章习题](150_laguerre_hard_edge_bessel_kernel_wishart_scaling.md#习题)

<div data-mb-solution="ch150-ex01-answer" data-mb-for="ch150-ex01">

由 (150.1) 取 $j=1,2$ 直接得
$$
L_1^\alpha(t)=\alpha+1-t,\qquad
L_2^\alpha(t)=\tfrac12(\alpha+2)(\alpha+1)-(\alpha+2)t+\tfrac12t^2.
$$
首系数分别为 $-1$ 和 $1/2$，与 $(-1)^j/j!$ 一致。以 $\Gamma(\alpha+1)$ 为归一化常数，Gamma 权下变量的一、二阶矩为 $\alpha+1$、$(\alpha+1)(\alpha+2)$。故 $L_1^\alpha$ 的未归一化平方积分等于 $\Gamma(\alpha+1)(\alpha+1)=\Gamma(\alpha+2)$。$L_2^\alpha$ 的平方积分可用二次 Rodrigues 公式核对：将一个 $L_2^\alpha$ 换成 $(2w_\alpha)^{-1}(t^{\alpha+2}e^{-t})''$，两次分部积分，另一 $L_2^\alpha$ 的二阶导数为一，故平方积分等于 $\frac12\int_0^\infty t^{\alpha+2}e^{-t}dt=\Gamma(\alpha+3)/2$，正合 (150.2)。

</div>

<div data-mb-solution="ch150-ex02-answer" data-mb-for="ch150-ex02">

$\alpha=0$ 时，$L_j^0(0)=1$，平方范数 $H_j^0=\Gamma(j+1)/j!=1$，权在零点为一。因此 $\mathscr K_n(0,0)=(4n)^{-1}\sum_{j=0}^{n-1}1=1/4$。又 $G_0(0)=1$，代入 (150.6) 得 $\overline{\mathcal B}_0(0,0)=\tfrac14\int_0^1dv=1/4$。Jacobi 均匀端权中原核零点为 $\sum_{j=0}^{n-1}(2j+1)=n^2$，乘硬边尺度因子 $1/(4n^2)$ 后也正好为 $1/4$。这显示两个不同原尺度的归一化都准确得到同一强度。

</div>

<div data-mb-solution="ch150-ex03-answer" data-mb-for="ch150-ex03">

Laguerre 低次部分的加权核上界是 $C_L(\delta+1/n)^{\alpha+1}$，所以 $\alpha=-3/4$ 时对 $\delta$ 的误差幂为 $1/4$。Jacobi 的同一参数由定理 148.3 给幂 $2\alpha+2=1/2$。这两个低次范围在 Riemann 和的坐标含义并不相同：在 Jacobi 积分中 $v^2$ 是 Laguerre 积分中 $v$ 的对应参数。用变量代换 $v_{\mathrm L}=v_{\mathrm J}^2$ 后，Jacobi 的被积函数及系数变成 Laguerre 的一样，因此得到同一个加权 Bessel 核。不同的低次频段误差与同一极限并不矛盾。

</div>

<div data-mb-solution="ch150-ex04-answer" data-mb-for="ch150-ex04">

列数差 $q=2$，未归一化 $W=XX^*$ 的 Laguerre 权参数为二。其最小值应乘 $4n$，即 $4n\lambda_{\min}(W)$ 的极限尾函数为 $E_2(s)$。对于 $S_1=W/n$，须乘 $4n^2$；对于 $S_2=W/(n+2)$，须乘 $4n(n+2)$，这三个随机量在有限 $n$ 完全相等。所以得到同一 $E_2$ 尾函数。因为 $(n+2)/n\to1$，若用 $4n^2$ 乘第三个矩阵的最小值，高维极限也相同，但三者不再有限维严格相等。

</div>

<div data-mb-solution="ch150-ex05-answer" data-mb-for="ch150-ex05">

由 (150.7)，极限最小根低于 $s$ 的概率为 $1-E_\alpha(s)$，由 (149.2) 得首项
$$
\frac{s^{\alpha+1}}{4^{\alpha+1}(\alpha+1)^2\Gamma(\alpha+1)^2}.
$$
$\alpha=0$ 时为 $s/4$（线性）；$\alpha=1$ 时为 $s^2/64$（二次）。所以端点权从常数阶改为线性消失阶后，极限中极短的最小根向零逼近的概率多下降一个幂次。这是关于硬边缘最小根的概率规律，并不意味着其他每个相邻间距都按相同指数变化。

</div>

## 第一百五十一章

[返回本章习题](151_integer_laguerre_smallest_root_modified_bessel_determinant.md#习题)

<div data-mb-solution="ch151-ex01-answer" data-mb-for="ch151-ex01">

令 $q=2$，行列式为
$$
\Pr_2(T_{\min}>a)=e^{-na}\Big[(L_n^0(-a))^2-L_{n+1}^{-1}(-a)L_{n-1}^1(-a)\Big].
$$
在 $a=0$ 时，由 (151.2)，$L_n^0(0)=1$、$L_{n+1}^{-1}(0)=\binom n{n+1}=0$、$L_{n-1}^1(0)=\binom n{n-1}=n$，因此行列式为 $1-0\cdot n=1$，和有限最小根严格正的概率相符。

</div>

<div data-mb-solution="ch151-ex02-answer" data-mb-for="ch151-ex02">

(151.2) 直接给 $L_2^{-1}(z)=-z+z^2/2$，而 $L_2^{-2}(z)=z^2/2$。用 (151.4)，前者为 $(-z)(1!/2!)L_1^1(z)=(-z/2)(2-z)=-z+z^2/2$，后者为 $z^2(0!/2!)L_0^2(z)=z^2/2$。一致。虽然对应原权 $z^{-1}e^{-z}$ 或 $z^{-2}e^{-z}$ 在零点不可积，这里使用的只是有限多项式恒等式，不要求负参数处存在正交测度。

</div>

<div data-mb-solution="ch151-ex03-answer" data-mb-for="ch151-ex03">

由修正 Bessel 级数，$I_0(\sqrt s)=1+s/4+s^2/64+s^3/2304+O(s^4)$，$I_1(\sqrt s)=\sqrt s/2+s^{3/2}/16+s^{5/2}/384+O(s^{7/2})$。因此
$$
I_0^2-I_1^2=1+s/4+s^2/32+5s^3/2304+O(s^4).
$$
乘 $e^{-s/4}=1-s/4+s^2/32-s^3/384+O(s^4)$ 后，一次项和二次项都抵消，得到 $E_2(s)=1-s^3/2304+O(s^4)$。在 (149.2) 取 $\alpha=2$，首常数为 $1/[4^3\cdot3^2\Gamma(3)^2]=1/2304$，吻合。这次抵消必须保留到三次项才看得到正确的零端概率阶。

</div>

<div data-mb-solution="ch151-ex04-answer" data-mb-for="ch151-ex04">

由 Toeplitz 表示 $E_q(s)=e^{-s/4}D_q(e^f)$，其中 $f(\theta)=\sqrt s\cos\theta$，常数 Fourier 项为零，正频系数为 $a_1=\sqrt s/2$、其余为零。定理 130.3 给 $1\le D_q(e^f)\le\exp(|a_1|^2)=e^{s/4}$，乘前因子即 $e^{-s/4}\le E_q(s)\le1$。且定理 130.3 给 $D_q(e^f)$ 在 $q\to\infty$ 时趋于 $e^{s/4}$，故 $E_q(s)\to1$；$q=0$ 的空行列式值也在此界内。这里先取点数的硬边缘极限定义 $E_q$，然后让固定参数整数 $q$ 增大，不能直接得出原始点数、参数同时增长的完整极值规律。

</div>

<div data-mb-solution="ch151-ex05-answer" data-mb-for="ch151-ex05">

由 $q=1$ 公式，$\Pr(T_{\min}>t/n)=e^{-t}L_n^0(-t/n)$。将定理 150.1 的参数取为 $\alpha=0,x=-4t$ 得 $L_n^0(-t/n)\to G_0(-4t)=I_0(2\sqrt t)$，所以极限尾概率为 $e^{-t}I_0(2\sqrt t)$。因硬边缘尺度 $4nT_{\min}$ 的阈值 $s=4t$，(151.7) 给 $E_1(s)=e^{-s/4}I_0(\sqrt s)=e^{-t}I_0(2\sqrt t)$，完全一致。若写成 $nT_{\min}$ 的极限，必须保留参数 $2\sqrt t$，不要漏掉因坐标约定产生的二。

</div>

## 第一百五十二章

[返回本章习题](152_long_ginibre_singular_value_joint_clt_haar_flags.md#习题)

<div data-mb-solution="ch152-ex01-answer" data-mb-for="ch152-ex01">

$n=2$ 时，$F_{1,d}=\frac12\sum_{a=1}^d\log G_{a,1}$，$F_{2,d}-F_{1,d}=\frac12\sum_{a=1}^d\log G_{a,2}$，其中 $G_{a,1}\sim\operatorname{Gamma}(2,1)$、$G_{a,2}\sim\operatorname{Gamma}(1,1)$ 且全部独立。两奇异值的对数中心分别为 $d\psi(2)/2=d(1-\gamma)/2$ 和 $d\psi(1)/2=-d\gamma/2$，各自除以 $\sqrt d$ 后的极限方差为 $\psi_1(2)/4=\pi^2/24-1/4$、$\psi_1(1)/4=\pi^2/24$。定理 152.4 保证这两个极限独立；有限 $d$ 的两个奇异值并不因此独立。

</div>

<div data-mb-solution="ch152-ex02-answer" data-mb-for="ch152-ex02">

原矩阵的右奇异基为坐标基，最佳一维体积为 $s_1$。给定向量像的范数归一化为
$$
\frac{\|PQ\|}{s_1}=\sqrt{\cos^2\theta+(s_2/s_1)^2\sin^2\theta}.
$$
由于 $0<s_2/s_1\le1$，该式介于 $|\cos\theta|$ 与一之间，而重合子块行列式正是 $\cos\theta$。若 $s_2/s_1\to0$，归一化体积趋于 $|\cos\theta|$，说明一个固定方向的体积可能远小于最优方向，但比例误差受一个只由两者方向重合决定的量控制。

</div>

<div data-mb-solution="ch152-ex03-answer" data-mb-for="ch152-ex03">

$n=3$ 时，条件数对数增长中心为 $d(\psi(3)-\psi(1))/2=d(1+1/2)/2=3d/4$。除以 $\sqrt d$ 的中心化极限方差是
$$
\tfrac14[\psi_1(3)+\psi_1(1)]=\tfrac14[2(\pi^2/6)-1-1/4]=\pi^2/12-5/16.
$$
两个端高斯是不同分量，独立性允许方差相加。$n=1$ 时最大、最小奇异值是同一个量；条件数恒为一，其对数恒为零，增长率与波动方差均为零，而不能把同一变量的相减按独立变量处理。

</div>

<div data-mb-solution="ch152-ex04-answer" data-mb-for="ch152-ex04">

极限最大二体积中心化量为 $Z_1+Z_2$，全四体积为 $Z_1+Z_2+Z_3+Z_4$。因各 $Z_j$ 相互独立，协方差是 $\operatorname{Var}Z_1+\operatorname{Var}Z_2=[\psi_1(4)+\psi_1(3)]/4>0$。所以它们虽然各自高斯、联合高斯，但不是独立的；这来自共享同样的前两个增量，而非随机矩阵各方向的简单双重计数。

</div>

<div data-mb-solution="ch152-ex05-answer" data-mb-for="ch152-ex05">

夹逼 (77.4) 表明最优体积和有限个坐标体积的最大值只差固定因子，除以长度取对数时可忽略这固定因子，从而得强大数律。但是要控制 $\sqrt d$ 尺度波动，仍需要知道各个坐标体积的联合分布及其最大值如何波动；一个个固定方向的 CLT 不能证明最大值仍有同一个高斯极限。定理 152.3 用 Haar 旗标与右奇异子空间的重合量 $B_{n,r}$，给最佳体积与一个固定旗标（借右不变性的分布替换）的对数差在全部乘积长度上一致紧。其差除以 $\sqrt d$ 遂依概率趋零，直接将固定旗标的联合 CLT 转移到奇异值。这一方向误差控制补足了原最大值夹逼留下的缺口。

</div>

## 第一百五十三章

[返回本章习题](153_long_ginibre_singular_volume_log_mgf_large_deviations.md#习题)

<div data-mb-solution="ch153-ex01-answer" data-mb-for="ch153-ex01">

由 (153.1)，$n=3,r=1$ 时 $b_{3,1}(p)=2\Gamma(1+p/2)/\Gamma(3+p/2)$，故 $b_{3,1}(2)=1/3$、$b_{3,1}(-1)=2\Gamma(1/2)/\Gamma(5/2)=8/3$。Haar 第一列是复均匀球面，第一坐标模平方 $D$ 服从 Beta$(1,2)$（可由独立标准复高斯模平方的 Gamma 比值证明）。所以 $\mathbb ED=1/3$，$\mathbb E D^{-1/2}=2\int_0^1x^{-1/2}(1-x)dx=8/3$，恰与前两矩相同。

</div>

<div data-mb-solution="ch153-ex02-answer" data-mb-for="ch153-ex02">

取 $n=4,r=2,p=-1$，分子各项为 $\Gamma(1/2)/\Gamma(1)=\sqrt\pi$、$\Gamma(3/2)/\Gamma(2)=\sqrt\pi/2$。分母对应 $j=3,4$，分别为 $\Gamma(5/2)/\Gamma(3)=3\sqrt\pi/8$、$\Gamma(7/2)/\Gamma(4)=5\sqrt\pi/16$。因此 $b_{4,2}(-1)=(\pi/2)/(15\pi/128)=64/15$。由 (153.2)，所求尾界为 $\Pr(S_2(P_d)-F_{2,d}>t)\le(64/15)e^{-t}$，对全部 $d$ 成立。若右侧大于一，可同时取概率的平凡上界一。

</div>

<div data-mb-solution="ch153-ex03-answer" data-mb-for="ch153-ex03">

$\Lambda_2(2)=\log(\Gamma(2)/\Gamma(1))+\log(\Gamma(3)/\Gamma(2))=\log 2$。当 $r=n=2$，$S_{2,d}=\log|\det P_d|$ 恰等于全旗标对数体积，两者无方向误差，Haar 重合因子 $B_{2,2}=1$。所以 $\mathbb E e^{2S_{2,d}}=\exp(d\Lambda_2(2))=2^d$ 是每个 $d$ 的精确式，$d^{-1}\log\mathbb E e^{2S_{2,d}}=\log2$ 不只在极限中成立。

</div>

<div data-mb-solution="ch153-ex04-answer" data-mb-for="ch153-ex04">

$n=3,r=1$ 时，$\Lambda_1(p)=\log\Gamma(3+p/2)-\log\Gamma(3)$，因此 $\mu_1=\Lambda_1'(0)=\psi(3)/2=3/4-\gamma/2$；$\ell_1=\lim_{p\downarrow-2}\psi(3+p/2)/2=\psi(2)/2=(1-\gamma)/2$。故严格左尾速率公式 (153.8) 适用于 $(1-\gamma)/2<x<3/4-\gamma/2$。在 $x$ 不大于 $\ell_1$ 时，所需倾斜参数不在已证明的 $p>-2$ 范围，本章不声称该左尾区间的完整速率。右尾公式则适用于所有 $x>\mu_1$。

</div>

<div data-mb-solution="ch153-ex05-answer" data-mb-for="ch153-ex05">

令 $v_r=\Lambda_r''(0)=\tfrac14\sum_{j=n-r+1}^n\psi_1(j)>0$。当 $x\to\mu_r$，由 $\Lambda_r'(p_x)=x$ 与 Taylor 展开，$p_x=(x-\mu_r)/v_r+O((x-\mu_r)^2)$。再用 $\Lambda_r(p)=\mu_r p+v_rp^2/2+O(p^3)$（$\Lambda_r(0)=0$），得
$$
I_r(x)=p_x(x-\mu_r)-v_r p_x^2/2+O(p_x^3)
=\frac{(x-\mu_r)^2}{2v_r}+O((x-\mu_r)^3).
$$
第 152.5 节最大外幂体积的中心化高斯极限方差为对应 $r$ 个独立增量的方差之和，恰等于 $v_r$。因此速率函数的局部二次项和该中心极限方差一致。这里从精确指数矩得出了局部率函数，不是反过来只用中心极限定理猜测大偏差。

</div>

## 第一百五十四章

[返回本章习题](154_truncated_haar_qr_beta_diagonal_and_product_exponents.md#习题)

<div data-mb-solution="ch154-ex01-answer" data-mb-for="ch154-ex01">

由 (154.2)，$R_{11}^2\sim\operatorname{Beta}(2,1)$、$R_{22}^2\sim\operatorname{Beta}(1,1)$，密度在 $(0,1)$ 上分别为 $2x$、一，均值为 $2/3,1/2$，相互独立。截断块是 $3$ 阶酉阵的 $2$ 阶左上方块，底下共有一行，故上一章的恒等式 $A^*A=I-B^*B$ 说明至少有一个奇异值平方等于一。QR 的两个对角平方衡量在固定列顺序中每步正交化产生的方向残差，和奇异值平方不是同一个集合，故它们服从连续 Beta 律并无矛盾。

</div>

<div data-mb-solution="ch154-ex02-answer" data-mb-for="ch154-ex02">

$n=3,M=2$，所以 $k_1=3,k_2=2,k_3=1$。由 (154.8)，
$$
(\mu_1,\mu_2,\mu_3)=(-7/24,-5/12,-3/4),\qquad
(v_1,v_2,v_3)=(25/576,13/144,5/16).
$$
其中 $\mu_1=-\frac12(1/3+1/4)$、$v_1=\frac14(1/9+1/16)$；其余同理。可见 $\mu_1>\mu_2>\mu_3$，它们皆负，对应降序奇异值的长期衰减。方差均为正，且在这里随更快衰减的方向增大。

</div>

<div data-mb-solution="ch154-ex03-answer" data-mb-for="ch154-ex03">

QR 给 $|\det A|^2=\prod_{j=1}^n R_{jj}^2$，由定理 154.1 这些 Beta 因子独立。$\operatorname{Beta}(k,M)$ 的均值（取 (154.3) 的 $p=1$）为 $k/(k+M)$，故
$$
\mathbb E|\det A|^2=\prod_{k=1}^n\frac{k}{k+M}=\frac{n!M!}{(n+M)!}.
$$
这一结果也正说明完整 $n$ 维体积平均有所损失。即使部分奇异值在每次截断中等于一，全部奇异值的积的平方的均值仍严格小于一（$M\ge1$）。

</div>

<div data-mb-solution="ch154-ex04-answer" data-mb-for="ch154-ex04">

$n=2,M=3$ 时，两个中心分别为 $\mu_1=-\frac12(1/2+1/3+1/4)=-13/24$、$\mu_2=-\frac12(1+1/2+1/3)=-11/12$。故 $\log\kappa_2(P_d)$ 的长期中心为 $d(\mu_1-\mu_2)=3d/8$。联合独立高斯极限使差的方差为
$$
v_1+v_2=\tfrac14(1/4+1/9+1/16+1+1/4+1/9)=257/576.
$$
所以中心化后除以 $\sqrt d$ 趋于 $N(0,257/576)$，不需要假设有限长度的两个奇异值相互独立。

</div>

<div data-mb-solution="ch154-ex05-answer" data-mb-for="ch154-ex05">

若所有因子均乘 $c$，则新的乘积为 $c^d P_d$。任意奇异值乘以 $c^d$，故对数加 $d\log c$，长期指数全部平移 $\log c$、中心化波动和奇异值之比完全不变。对确定酉阵 $V,W$，$V(cA)W=c(VAW)\stackrel d=cA$，所以左右酉不变性仍成立。这也可用第 154 章的 QR 增量看出：每步对角线乘 $c$，其对数只是增加确定常数而保留原随机方差。

</div>

## 第一百五十五章

[返回本章习题](155_nonstationary_truncated_haar_product_fluctuations_and_deviations.md#习题)

<div data-mb-solution="ch155-ex01-answer" data-mb-for="ch155-ex01">

$n=1$ 时 $k_1=1$，$M=1$ 的均值为 $-1/2$、方差为 $1/4$，$M=2$ 的均值为 $-3/4$、方差为 $5/16$。当 $d$ 为偶数，二类各出现 $d/2$ 次，故 $m_{d,1}=-5d/8$，$v_{d,1}=9d/32$。由定理 155.1，$\log s_1(P_d)/d\to-5/8$ 几乎必然（奇数步多出至多一个固定均值的影响不改变该极限）；沿偶数步，$(\log s_1(P_d)+5d/8)/\sqrt{9d/32}\Rightarrow N(0,1)$，全序列也可使用各自的精确累计中心和方差。

</div>

<div data-mb-solution="ch155-ex02-answer" data-mb-for="ch155-ex02">

Beta 对数的一半的累积量由对数 Gamma 比的微分给 $\kappa_4=[\psi_3(k)-\psi_3(k+M)]/16=(6/16)\sum_{h=0}^{M-1}(k+h)^{-4}$，非负且被 $\psi_3(k)/16=\tfrac38\sum_{h\ge0}(k+h)^{-4}$ 统一控制。当 $M=1$，$\kappa_4=3/(8k^4)$，方差为 $1/(4k^2)$。中心化指数矩在四阶的 Taylor 系数告诉我们第四中心矩为 $\kappa_4+3v^2$，故其值是 $3/(8k^4)+3/(16k^4)=9/(16k^4)$。

</div>

<div data-mb-solution="ch155-ex03-answer" data-mb-for="ch155-ex03">

当 $M_a=a$，$N_a=n+a$，所以 $\sum_{a\le d}N_a^{-1}\le\sum_{a\le d}a^{-1}=O(\log d)=o(\sqrt d)$。由 (155.5)，$m_{d,j}-d\psi(k_j)/2=o(\sqrt d)$。且 $v_{d,j}/d\to\psi_1(k_j)/4$ 由 Cesàro 平均成立。因而 (155.4) 经 Slutsky 变换后给
$$
\left(\frac{\log s_j(P_d)-d\psi(k_j)/2}{\sqrt d}\right)_{j=1}^n
\Rightarrow (Z_j)_{j=1}^n,
\qquad Z_j\sim N(0,\psi_1(k_j)/4)\text{ 独立}.
$$
这正好与固定维数标准 Ginibre 乘积的中心极限相同，但这里是通过时变 Beta 增量的精确中心及方差得到，不是将长矩阵乘积直接替换为一个 Ginibre 乘积。

</div>

<div data-mb-solution="ch155-ex04-answer" data-mb-for="ch155-ex04">

因为 $N_a=n+\lfloor\sqrt a\rfloor=\sqrt a+O(1)$，得 $N_a^{-1}=a^{-1/2}+O(a^{-1})$。用积分比较 $\sum_{a\le d}a^{-1/2}=2\sqrt d+O(1)$，且 $\sum_{a\le d}N_a^{-2}=O(\log d)$。代入 (155.5)，
$$
\frac{m_{d,j}-d\psi(k_j)/2}{\sqrt d}\to\frac{j-1/2}{2}\cdot2=j-1/2.
$$
故若使用固定 Ginibre 中心并除以 $\sqrt d$，极限分量应为 $N(j-1/2,\psi_1(k_j)/4)$（相互独立），而不是均值零。中心每一步的误差虽然趋零，累计在波动尺度上却不可忽略，这一例说明用逐步精确漂移的必要性。

</div>

<div data-mb-solution="ch155-ex05-answer" data-mb-for="ch155-ex05">

此时 $k=1,M=1$，Beta 律在 $(0,1)$ 均匀，所以 $\mathbb EB^{p/2}=1/(1+p/2)$ 对 $p>-2$ 有效。故 $\Lambda_{1,1}(p)=-\log(1+p/2)$、$\Lambda_{1,1}'(p)=-1/(p+2)$，斜率范围是 $(-\infty,0)$。当 $x<0$，逆参数为 $p_x=-1/x-2$，速率函数为
$$
I(x)=p_xx+\log(1+p_x/2)=-1-2x+\log(-1/(2x)).
$$
均值 $\mu=-1/2$ 令首二项和为零、对数项为零，故 $I(\mu)=0$。所有 $x<0$ 的非均值阈值都在命题 155.2 的对应两尾范围内，但正 $x$ 在本收缩模型中不可能出现。

</div>

## 第一百五十六章

[返回本章习题](156_truncated_haar_matrix_ball_schur_eigenvalue_density.md#习题)

<div data-mb-solution="ch156-ex01-answer" data-mb-for="ch156-ex01">

当 $n=1,N=M+1$ 时，(156.2) 给圆盘内密度 $\Gamma(M+1)/[\pi\Gamma(M)]\cdot(1-|a|^2)^{M-1}=(M/\pi)(1-|a|^2)^{M-1}$，盘外为零。令 $t=|a|^2$，则 $d^2a=dt\,d\theta/2$，角度积分给模平方密度 $M(1-t)^{M-1}$，$0<t<1$。这恰是 Beta$(1,M)$；标量的 QR 对角平方就是 $|a|^2$，与 (154.2) 一致。

</div>

<div data-mb-solution="ch156-ex02-answer" data-mb-for="ch156-ex02">

$n=2,M=2,N=4$，(156.2) 的幂指数为零，常数为 $\Gamma(4)\Gamma(3)/(\pi^4\Gamma(2)\Gamma(1))=12/\pi^4$，密度在 $I_2-AA^*\succ0$ 的开算子球内为该常数。该约束涉及全部元素的联合 Gram 矩阵。比如四个元素全部接近正实数 $0.8$ 的一个开邻域，各元素模均小于一，但矩阵算子范数接近 $1.6>1$，因此这一区域在分量独立均匀圆盘分布中具有正概率，却在算子球分布中概率为零。约束域不同，故不能视为独立乘积律。

</div>

<div data-mb-solution="ch156-ex03-answer" data-mb-for="ch156-ex03">

在 $m=2$ 时，$T=\begin{pmatrix}b&v\\0&z\end{pmatrix}$。正定约束等价于 $|b|,|z|<1$ 且 $|v|^2<(1-|b|^2)(1-|z|^2)$，行列式为 $(1-|b|^2)(1-|z|^2)-|v|^2$。置 $v=\sqrt{(1-|b|^2)(1-|z|^2)}u$，积分变为 $(1-|b|^2)^{p+1}(1-|z|^2)^{p+1}\int_{|u|<1}(1-|u|^2)^p d^2u$。极坐标给 $c_{2,p}=\pi\int_0^1(1-t)^pdt=\pi/(p+1)$。两对角因子的幂均是 $p+1$，与 (156.3) 先消去 $z$ 得 $p+m-1=p+1$、最后内块幂 $p+1$ 一致。

</div>

<div data-mb-solution="ch156-ex04-answer" data-mb-for="ch156-ex04">

$n=M=2$ 时，$h_0=\pi B(1,2)=\pi/2$、$h_1=\pi B(2,2)=\pi/6$。所以 $K_{2,2}(z,z)=(1-|z|^2)(2+6|z|^2)/\pi$（$|z|<1$），盘外为零。换元 $t=|z|^2$ 后积分为 $\int_0^1(1-t)(2+6t)dt=2$，正好等于谱点总数。这里的强度并非已归一为一的单个随机标号点密度，后者需再除以二。

</div>

<div data-mb-solution="ch156-ex05-answer" data-mb-for="ch156-ex05">

从最初 $n$ 个完整 Haar 正交列的正交性，$A^*A+B^*B=I_n$，其中底部 $B$ 只有 $M$ 行，故 $B^*B$ 的秩至多 $M<n$。所以 $A^*A$ 必有特征值一，其重数至少 $n-M$，严格正定的约束 $I-A^*A\succ0$ 失效。$I-AA^*$ 也因平方奇异值相同而非严格正定。然而模一奇异值不是模一特征值。例如 $\begin{pmatrix}0&1\\0&0\end{pmatrix}$ 具有奇异值一和零，却只有零特征值；它甚至可由一个 $3$ 阶循环置换酉矩阵的左上 $2$ 阶块得到。故对矩阵球边界的这一确定性结论并不能自动推出随机特征值一定在单位圆周上。

</div>

## 第一百五十七章

[返回本章习题](157_truncated_haar_beta_radii_macroscopic_circular_limits.md#习题)

<div data-mb-solution="ch157-ex01-answer" data-mb-for="ch157-ex01">

根据表示，$B_1\sim\operatorname{Beta}(1,2)$、$B_2\sim\operatorname{Beta}(2,2)$ 独立。它们的 CDF 分别为 $1-(1-t)^2$ 和 $3t^2-2t^3$。在 $t=1/2$ 处为 $3/4,1/2$，所以 $\Pr(R(A)^2\le1/2)=(3/4)(1/2)=3/8$。原特征值的任意均匀重标号相当于把这两个独立但不同分布的 Beta 随机变量随机排序，标号后的各变量均有混合边际，联合密度却是两个配对项的混合，一般不等于边际之积。独立的明确标签是 Beta 表示中的形状参数 $k$，而非原谱随意编号。

</div>

<div data-mb-solution="ch157-ex02-answer" data-mb-for="ch157-ex02">

$\gamma=2$ 时，支持半径 $1/\sqrt3$。模平方 CDF 在 $t\le1/3$ 为 $2t/(1-t)$，故在 $1/4$ 处为 $2/3$。由平面密度 (157.3)，整个支持盘的总质量为
$$
\int_0^{1/3}\frac{2}{(1-t)^2}dt=2[(1-t)^{-1}]_0^{1/3}=1.
$$
这里积分变量是平方半径，角度积分产生的 $\pi$ 因子已经和密度分母的 $\pi$ 抵消。

</div>

<div data-mb-solution="ch157-ex03-answer" data-mb-for="ch157-ex03">

经验模平方均值的极限由推前分布给 $\int_0^1v/(v+\gamma)dv=1-\gamma\log((\gamma+1)/\gamma)$。$\gamma=1$ 时为 $1-\log2$。当 $\gamma\to\infty$，展开 $\log(1+1/\gamma)=1/\gamma-1/(2\gamma^2)+O(\gamma^{-3})$，得到均值 $1/(2\gamma)+O(\gamma^{-2})$。因而放大模平方乘 $\gamma$ 后的极限平均值趋于 $1/2$，与单位圆盘均匀面积概率的模平方均值相符。这个先固定比值再令比值增长的迭代计算，与推论 157.4 的直接增长比值结论是两个不同的逻辑步骤。

</div>

<div data-mb-solution="ch157-ex04-answer" data-mb-for="ch157-ex04">

在同一个概率空间取独立指数变量 $E_1,\ldots,E_n$、独立 $H\sim\operatorname{Gamma}(M,1)$，令 $G_k=\sum_{i=1}^kE_i$，则各 $G_k\sim\operatorname{Gamma}(k,1)$。对每个 $k$，比值 $G_k/(G_k+H)$ 服从 Beta$(k,M)$，并因 $G_k$ 非减而依路径随 $k$ 非减。所以在分布上 $\Pr(B_k>u)\le\Pr(B_n>u)$。该耦合是用于比较边际分布，并不声称定理 157.1 中那组独立变量也路径有序。对原谱半径使用未标号独立表示和并集界，得到 $\Pr(R(A)^2>u)\le\sum_{k=1}^n\Pr(B_k>u)\le n\Pr(B_n>u)$，正是定理 157.3 的关键上界。

</div>

<div data-mb-solution="ch157-ex05-answer" data-mb-for="ch157-ex05">

$M_n=n^2$ 给放大因子 $\sqrt{M_n/n}=\sqrt n$。推论 157.4 说明 $\sqrt n R(A)\to1$ 依概率，故原谱半径的首阶概率尺度为 $n^{-1/2}$。放大谱的经验模平方均值趋于 $\int_0^1t\,dt=1/2$（用放大谱半径趋一额外控制原本无界的平方测试函数）。虽然原经验谱在不放大时趋于 $\delta_0$，这个结论只说谱都缩向零，不能给出缩小的具体速率或放大后仍保留的非退化圆盘分布。推论 157.4 提供了这两个额外信息。

</div>

## 第一百五十八章

[返回本章习题](158_beta_uniform_moderate_deviation_tail_estimates.md#习题)

<div data-mb-solution="ch158-ex01-answer" data-mb-for="ch158-ex01">

$a=b=n$ 时 $S=2n$、$\mu=1/2$、$\sigma^2=1/[4(2n+1)]$。$g(x)=(n-1)[\log x+\log(1-x)]$，故 $g'(1/2)=(n-1)(2-2)=0$、$g''(1/2)=-8(n-1)$。于是 $\sigma^2g''(1/2)=-2(n-1)/(2n+1)=-1+3/(2n+1)$，与所需的 $-1+O(n^{-1})$ 一致。对称 Beta 在均值处对数密度的一阶导数严格为零，而一般不对称参数中此导数只是有界量。

</div>

<div data-mb-solution="ch158-ex02-answer" data-mb-for="ch158-ex02">

由 Mills 渐近 $\bar\Phi(u)\sim\phi(u)/u$，在 $u=\sqrt{\log n}$ 时，$e^{-u^2/2}=n^{-1/2}$，故
$$
\bar\Phi(\sqrt{\log n})\sim\frac{1}{\sqrt{2\pi n\log n}}.
$$
该尾概率趋零。普通 CLT 甚至只直接给固定阈值的分布函数收敛；即使另有某个绝对误差为 $o(1)$ 的近似，在本阈值处其误差仍可能远大于这个 $n^{-1/2}(\log n)^{-1/2}$ 主项，不能由此断言相对误差趋零。定理 158.3 正是针对这种问题证明的更强估计。

</div>

<div data-mb-solution="ch158-ex03-answer" data-mb-for="ch158-ex03">

$t=(\log n)^2$ 对任意固定 $L$，最终都会超过 $L\log n$，因此不在原定理 (158.4) 的直接量词范围内。但这本身并不说明相对近似失效。事实上可沿用证明扩大窗口：对固定 $D>1$，$|u|\le D(\log n)^2$ 时仍有 $\mu+\sigma u$ 远离两个端点，且 Taylor 余项 $O((1+|u|^3)/\sqrt n)=O((\log n)^6/\sqrt n)\to0$。截断处对数密度导数仍至多 $-D(\log n)^2/2$，因此对数凹的远端尾积分界成立。相比于阈值 $(\log n)^2$ 的 Gaussian 尾，截断位置多出的指数因子约为 $\exp[-(D^2-1)(\log n)^4/2]$，仍可忽略。所以对这一扩大后的尺度，可以经过相应重做的统一证明得到相对近似，而不是直接援引原定理的范围。若增大更快的阈值，则须继续检查 Taylor 和远端控制，不能仅由本章推断无限范围。

</div>

<div data-mb-solution="ch158-ex04-answer" data-mb-for="ch158-ex04">

在此 $(1+t_n)|\varepsilon_n|=O((\log n)^3/\sqrt n)\to0$，所以根据 (158.5)，$\bar\Phi(t_n+\varepsilon_n)=(1+o(1))\bar\Phi(t_n)$。选择比 $C_0$ 大任意固定常数作为定理 158.3 中的 $L$，则充分大 $n$ 后移动阈值仍在其合法范围内。故 $\Pr(Z>t_n+\varepsilon_n)=(1+o(1))\bar\Phi(t_n)$，其中 $o(1)$ 仍能在给定合法 Beta 参数范围及统一误差常数内一致。阈值误差虽然除以单点概率看似很敏感，但这里的控制正好小于尾概率相对变化的尺度。

</div>

<div data-mb-solution="ch158-ex05-answer" data-mb-for="ch158-ex05">

由 (158.4) 取 $L=c_0$，充分大 $n$ 有 $\Pr(Z>c_0\log n)\le2\bar\Phi(c_0\log n)$。根据 Mills 上界，
$$
n^p\Pr(Z>c_0\log n)\le\frac{2}{\sqrt{2\pi}c_0\log n}\exp\left(p\log n-\tfrac12 c_0^2(\log n)^2\right)\to0.
$$
估计与 Beta 参数无关，所以在合法参数区间一致。当 $n$ 个较小形状的半径尾概率均被这样一个尾界支配时，求和后仍趋零；这一性质将在下一章排除远离最高形状的贡献。

</div>

## 第一百五十九章

[返回本章习题](159_truncated_haar_spectral_radius_gumbel_limit.md#习题)

<div data-mb-solution="ch159-ex01-answer" data-mb-for="ch159-ex01">

$M_n=n$ 时，$\mu_n=1/2$、$\sigma_n^2=1/[4(2n+1)]$、$\delta_n=\sqrt{2n+1}/(2n)$。所以 $b_n=\log(4n^2/(2n+1))=\log n+\log2+o(1)$。由 (159.3)，
$$
a_n^2=\log n-2\log\log n-\log\pi+o(1).
$$
其中常数是 $\log2-\log(2\pi)=-\log\pi$，且 $\log b_n=\log\log n+o(1)$。这给中心上移的精度，而不是只取 $a_n=\sqrt{\log n}$。

</div>

<div data-mb-solution="ch159-ex02-answer" data-mb-for="ch159-ex02">

令 $v_n=a_n+x/a_n$。由最高形状的 (159.5) 和 Mills 近似，$\Pr(B_{n,n}>t_n(x))\sim\phi(v_n)/v_n$。利用 (159.2) 的 $\phi(a_n)=\delta_n a_n^2$ 及 $\phi(v_n)/\phi(a_n)\to e^{-x}$，得到首项 $\delta_n a_n e^{-x}$。若误把所有半径都当作最高形状，估计的超阈数为 $n\delta_n a_n e^{-x}$，它因 $\delta_n\asymp n^{-1/2}$、$a_n\asymp\sqrt{\log n}$ 而发散，与 (159.8) 的有限极限不同。真正有贡献的只有最高区域内形状参数差大约 $1/(\delta_n a_n)$ 的有效数量级的谱点；各形状的尾概率随参数降低明显衰减。

</div>

<div data-mb-solution="ch159-ex03-answer" data-mb-for="ch159-ex03">

标准 Gumbel 分布函数为 $F(x)=e^{-e^{-x}}$，令 $F(x)=1/2$，解得 $e^{-x}=\log2$，故中位数为 $-\log\log2$。因为极限分布函数连续严格递增，有限标准化最大值的任一中位数也趋于该值。另一方面，在 $t_n(0)$ 阈值处 Poisson 超阈计数的极限均值为 $e^0=1$，恰两点的概率为 $e^{-1}1^2/2!=1/(2e)$。同一超阈计数的零点概率为 $1/e$，核对 $F(0)$。

</div>

<div data-mb-solution="ch159-ex04-answer" data-mb-for="ch159-ex04">

例如取 $M_n=n+\lfloor n^{3/4}\rfloor$，则 $\gamma=1$ 且 $M_n\ge n$。但实际中心的主项 $\mu_n=1/(2+n^{-1/4}+o(n^{-1/4}))=1/2-\tfrac14 n^{-1/4}+o(n^{-1/4})$，而 Gumbel 波动尺度为 $\sigma_n/a_n\asymp n^{-1/2}/\sqrt{\log n}$。二者的中心替换误差之比约为常数倍 $n^{1/4}\sqrt{\log n}\to\infty$。所以仅有环境比值收敛不保证能够在 Gumbel 尺度上以极限比例替代实际 $\mu_n$；必须保留有限维参数，或另有更强的比例收敛速率保证误差可忽略。

</div>

<div data-mb-solution="ch159-ex05-answer" data-mb-for="ch159-ex05">

归一化后的第二大模平方不超过 $x$ 等价于超过阈值 $t_n(x)$ 的特征值至多一个。由定理 159.6，该计数趋于均值 $\lambda=e^{-x}$ 的 Poisson 变量，故极限概率为 $e^{-\lambda}(1+\lambda)=e^{-e^{-x}}(1+e^{-x})$。最大模对应计数为零，故其分布函数只是 $e^{-e^{-x}}$。第二大值的分布函数在每个有限 $x$ 都更大，这也与其位置始终不超过最大值的确定性排序吻合。

</div>

## 第一百六十章

[返回本章习题](160_truncated_haar_bulk_kernel_mobius_covariance.md#习题)

<div data-mb-solution="ch160-ex01-answer" data-mb-for="ch160-ex01">

设 $p=|z|^2$。此时有限核仅含 $j=0$ 项，所以 $K_{1,2}(z,z)=2(1-p)/\pi$；由 (160.1)，$L_2(z,z)=2/[\pi(1-p)^2]$，对角比为 $(1-p)^3$。负二项模型等待三次成功，在此前没有失败等价于最初三次全部成功，概率也恰是 $(1-p)^3$。因而当 $p$ 接近一时，即使有限核及完整核都定义在盘内，二者也不能处处相互近似。

</div>

<div data-mb-solution="ch160-ex02-answer" data-mb-for="ch160-ex02">

宏观谱半径为 $r_*=1/\sqrt{1+3}=1/2$，所以 $|z_0|=1/3<r_*$，可以选择 $r$ 介于两者之间。由 (160.2) 的对角式，强度为 $M/[\pi(1-1/9)^2](1+o(1))=81M/(64\pi)(1+o(1))\sim243n/(64\pi)$。面积坐标的变化须乘以尺度平方，取局部长度 $\ell=(8/9)/\sqrt M$，则 $\ell^2 K_{n,M}(z_0,z_0)\to1/\pi$。此处直接线性化的首项与 Möbius 坐标的导数完全相符。

</div>

<div data-mb-solution="ch160-ex03-answer" data-mb-for="ch160-ex03">

取 $z=f(\zeta)$，由 (160.3) 有 $(1-|z|^2)^2=h^2(1-|\zeta|^2)^2/|d(\zeta)|^4$，而 $d^2z=h^2|d(\zeta)|^{-4}d^2\zeta$。因此
$$
L_M(z,z)d^2z=\frac{M}{\pi(1-|\zeta|^2)^2}d^2\zeta=L_M(\zeta,\zeta)d^2\zeta .
$$
这只说明完整核的强度面积形式不变，甚至尚未说明有限核的全盘行为。谱点相互独立还需高阶密度因子化；(160.6) 的两点密度在任意有限两点距离时已经严格小于一阶密度乘积，说明局部极限也不独立。

</div>

<div data-mb-solution="ch160-ex04-answer" data-mb-for="ch160-ex04">

由 (160.6) 强度归一化比为 $1-e^{-|u-v|^2}$。取 $u=0,v=1$ 后为 $1-e^{-1}$。令其等于 $1/2$ 得 $e^{-s^2}=1/2$，故两点间距 $s=\sqrt{\log2}$。这里距离是在局部 Ginibre 坐标中测量的，无需再乘 $\sqrt\pi$；一阶强度已经归一为 $1/\pi$。

</div>

<div data-mb-solution="ch160-ex05-answer" data-mb-for="ch160-ex05">

此时对角比为 $\Pr(J\le n-1)$，其中 $J$ 是直到第 $n+1$ 次成功（成功率 $1/2$）之前的失败数。写成 $n+1$ 个独立几何失败数的和，每项均值 1、方差 2，故 $J$ 的均值 $n+1$、方差 $2(n+1)$。标准化门槛为 $-2/\sqrt{2(n+1)}\to0$，由独立同分布中心极限定理和连续分布函数，该对角比趋于 $1/2$ 而不是 1。这是谱边处完整级数的有效截断，正说明引理的严格内区假设不能删去。

</div>

## 第一百六十一章

[返回本章习题](161_truncated_haar_bulk_local_statistics_separation.md#习题)

<div data-mb-solution="ch161-ex01-answer" data-mb-for="ch161-ex01">

对 $R>0$，每个 $0<p_k<1$，所以 $\log(1-p_k)<-p_k$，并且 $\sum_k p_k=R^2$。从第一项的严格不等式与其他项的非严格上界可得 $\sum_k\log(1-p_k)<-R^2$；该对数级数已证明有限。这给出 $0<\Pr(N_G(D_R)=0)<e^{-R^2}$。由于强度 $1/\pi$ 的均匀 Poisson 点过程在此盘内有均值 $R^2$ 的 Poisson 计数，其空洞概率恰为 $e^{-R^2}$，故谱排斥降低整个固定窗口为空的概率。

</div>

<div data-mb-solution="ch161-ex02-answer" data-mb-for="ch161-ex02">

独立 Bernoulli 部分和的方差为 $\sum_{k\le m}p_k(1-p_k)$，且独立尾部的均值趋零、方差不超过其均值，故部分和在 $L^2$ 收敛到 (161.2) 的几乎必然有限和。取极限得到方差级数 $\sum_{k\ge1}p_k(1-p_k)=R^2-\sum_{k\ge1}p_k^2$。因为第一项已经有严格正的方差且 $p_1^2>0$，总方差严格大于零、严格小于 $R^2$。无需把无限 Bernoulli 和当作有限生成多项式。

</div>

<div data-mb-solution="ch161-ex03-answer" data-mb-for="ch161-ex03">

不交窗口内的有序点对都是不同点，故 $E[N_G(B)N_G(C)]=\int_{B\times C}\rho_2(u,v)d^2u d^2v$。减去一阶均值乘积并用 (160.6)，得
$$
\operatorname{Cov}(N_G(B),N_G(C))=-\pi^{-2}\int_{B\times C}e^{-|u-v|^2}\,d^2u\,d^2v.
$$
指数处处严格正，若两集合面积正，积分严格正而协方差严格负。若距离至少为 $d$，则绝对值至多 $|B||C|e^{-d^2}/\pi^2$，量化了固定局部尺度下的相关衰减。

</div>

<div data-mb-solution="ch161-ex04-answer" data-mb-for="ch161-ex04">

令 $s=R^2$。有 $p_1=1-e^{-s}=s+O(s^2)$，故 $q=\sum_{k\ge2}p_k=s-p_1=O(s^2)$。由独立性，两个成功事件的交概率等于 $p_ip_j$；总二阶和至多 $p_1q+q^2/2=O(s^3)$。对任意有限子集，第一和第二阶 Bonferroni 不等式给空洞概率介于 $1-\sum p_k$ 与 $1-\sum p_k+\sum_{i<j}p_ip_j$ 之间。令子集扩为全部指标即得 $1-s+O(s^3)=1-R^2+O(R^6)$。这里不需逐项控制更高阶交事件，因为 Bonferroni 已经把它们的总体影响夹住。

</div>

<div data-mb-solution="ch161-ex05-answer" data-mb-for="ch161-ex05">

两中心都满足 $|z|<1/\sqrt3$，且相距 $1/3>0$ 固定。因此由定理 161.3，两个计数独立收敛，两窗皆空的极限为
$$
\prod_{i=1}^2\prod_{k=1}^\infty
\left(e^{-R_i^2}\sum_{j=0}^{k-1}\frac{R_i^{2j}}{j!}\right).
$$
固定原坐标距离保证定理 161.3 证明中的完整核归一化比例有统一小于一的上界，指数幂消灭交叉核。若距离仅为 $O(M^{-1/2})$，两中心可能出现在同一个有界微观区域内；若两者在共同局部坐标下形成不交的正面积极限窗口，也有严格负计数协方差（见习题 161.3），不能由宏观分离定理断言两个窗口独立。

</div>

## 第一百六十二章

[返回本章习题](162_truncated_haar_edge_kernel_complex_beta_limit.md#习题)

<div data-mb-solution="ch162-ex01-answer" data-mb-for="ch162-ex01">

此时 $H_{2,2}(p)=(1-p)^3(1+3p)=1-6p^2+8p^3-3p^4$，故 $H'=-12p+24p^2-12p^3=-12p(1-p)^2$。另一方面 $B(2,3)=1!2!/4!=1/12$，确实有 $-H'$ 等于相应的 Beta 密度。$H(0)=1,H(1)=0$，所以在实区间 $(0,1)$ 中它是 Beta$(2,3)$ 的存活概率；对复变量该等式的多项式部分仍成立，但不作概率解释。

</div>

<div data-mb-solution="ch162-ex02-answer" data-mb-for="ch162-ex02">

因为 $e^{-v^2/2}$ 是偶函数，变量替换 $v\mapsto-v$ 后，$\int_0^{-\xi}e^{-v^2/2}dv=-\int_0^\xi e^{-v^2/2}dv$，故 $\Psi(-\xi)=1-\Psi(\xi)$。对于 $\xi=it$，取虚轴线段 $v=is$，有
$$
\Psi(it)=\frac12-\frac{i}{\sqrt{2\pi}}\int_0^t e^{s^2/2}ds.
$$
实部恒等于 $1/2$，而当 $t\ne0$ 时虚部非零，故不可能作为实数概率。这也说明边缘关联所需的复尾值与单点强度采用的实尾值具有不同角色。

</div>

<div data-mb-solution="ch162-ex03-answer" data-mb-for="ch162-ex03">

$M=n$ 给 $r_n=1/\sqrt2$、$h_n=1/2$，局部长度为 $1/(2\sqrt n)$。中心 $u=0$ 的强度由 (162.7) 为 $1/(2\pi)$，而朝外一单位取 $u=1$，对应原坐标 $z=r_n+1/(2\sqrt n)+O(n^{-1})$（省略总旋转），其极限局部强度为 $\bar\Phi(2)/\pi$。后者严格小于中心强度。这是局部面积归一后的值，非原平面的未归一密度。

</div>

<div data-mb-solution="ch162-ex04-answer" data-mb-for="ch162-ex04">

根据 (162.7) 及紧致窗口上强度的一致收敛，极限平均点数为 $T/\pi\int_{-x}^x\bar\Phi(2s)ds$。把积分按正负两段合并并用 $\bar\Phi(2s)+\bar\Phi(-2s)=1$，得到 $\int_{-x}^x\bar\Phi(2s)ds=x$，所以均值为 $xT/\pi$。这恰等于同面积完整内区极限均值的一半，但不能由此推断高阶统计也恰好减少一半。

</div>

<div data-mb-solution="ch162-ex05-answer" data-mb-for="ch162-ex05">

此时一阶强度均为 $1/(2\pi)$，两点密度是
$$
\rho_2(0,it)=\pi^{-2}(1/4-e^{-t^2}|\Psi(-it)|^2).
$$
由习题 162.2 的表达式，$|\Psi(-it)|^2=1/4+(2\pi)^{-1}t^2+O(t^4)$，因 $\int_0^t e^{s^2/2}ds=t+O(t^3)$。乘 $e^{-t^2}=1-t^2+O(t^4)$，即得
$$
\rho_2(0,it)=\pi^{-2}\left(\frac14-\frac1{2\pi}\right)t^2+O(t^4).
$$
系数严格为正（$\pi>2$），仍表现二次排斥，但与完整内区的 $\pi^{-2}t^2$ 不同，也不等于简单把完整内核乘以 $1/2$ 的二点密度。

</div>

## 第一百六十三章

[返回本章习题](163_truncated_haar_edge_exterior_count_fluctuations.md#习题)

<div data-mb-solution="ch163-ex01-answer" data-mb-for="ch163-ex01">

$\gamma=1$，由 (163.6) 得 $E O_n(0)\sim\sqrt{n/\pi}$，$\operatorname{Var} O_n(0)\sim\sqrt{n/(2\pi)}$。所以方差与均值之比趋于 $1/\sqrt2$。Poisson 计数不论均值是否依赖 $n$，方差都严格等于均值；这里该比值严格小于 1，说明独立非同分布的 Bernoulli 表示不能近似成同均值 Poisson 法则来计算波动首项。

</div>

<div data-mb-solution="ch163-ex02-answer" data-mb-for="ch163-ex02">

$\sqrt n\delta_n\to\sqrt3/2$，所以 (163.5) 给
$$
\lim_{n\to\infty}\frac{EO_n(1)}{\sqrt n}
=\frac2{\sqrt3}(\phi(1)-\bar\Phi(1)).
$$
用 $\phi(1)\approx0.241971$、$\bar\Phi(1)\approx0.158655$，约得 $0.0962$。这时阈值位于边缘中心之外一标准差，计数的均值仍按 $\sqrt n$ 增长，而不是趋于某个常数。

</div>

<div data-mb-solution="ch163-ex03-answer" data-mb-for="ch163-ex03">

由 (163.4) 的积分形式和被积函数连续性，$A'(x)=-\bar\Phi(x)$；也可对 $A(x)=\phi(x)-x\bar\Phi(x)$ 求导，用 $\phi'=-x\phi$ 与 $\bar\Phi'=-\phi$ 相消。因 $O_n(x)-O_n(y)$ 正好数两阈值之间的环带，由 (163.5)，归一均值极限为 $A(x)-A(y)=\int_x^y\bar\Phi(u)du$。这里阈值定义使用实际有限维均值和标准差，因而无需额外的环境比收敛速度假设。

</div>

<div data-mb-solution="ch163-ex04-answer" data-mb-for="ch163-ex04">

每个独立半径给环带成功概率 $q_{j,n}=p_{j,n}(x)-p_{j,n}(y)$，故方差为 $\sum_j q_{j,n}(1-q_{j,n})$。令 $q(u)=\bar\Phi(x+u)-\bar\Phi(y+u)$（$u\ge0$）。由引理 163.1 有窗口一致近似，远处 $0\le q_{j,n}(1-q_{j,n})\le p_{j,n}(x)$，使用引理 163.2 的尾和后，Riemann 极限给归一方差 $\int_0^\infty q(u)(1-q(u))du$。写 $a=\bar\Phi(x+u),b=\bar\Phi(y+u)$，则 $(a-b)(1-a+b)=a(1-a)+b(1-b)-2b(1-a)$。逐项积分即等于 $V(x)+V(y)-2C(x,y)$，也正是由两次外侧计数的方差与协方差所得结果。

</div>

<div data-mb-solution="ch163-ex05-answer" data-mb-for="ch163-ex05">

定理中的随机波动乘 $\sqrt{\delta_n}$，故若要保持同一中心 Gaussian 极限，需要 $\sqrt{\delta_n}(EO_n(0)-\sqrt{n/\pi})\to0$。因为 $\delta_n\asymp n^{-1/2}$，等价于中心替换误差为 $o(n^{1/4})$。但均值等价式只保证误差 $o(\sqrt n)$；例如一个误差量级 $n^{1/3}$ 与等价式相容，却在 $n^{1/4}$ 的波动尺度上发散。这不是说实际均值必有如此误差，而是说明需要另外证明更高精度才可替换，不能从首项等价式直接推断。

</div>

## 第一百六十四章

[返回本章习题](164_dyson_brownian_eigenvalue_sde_noncollision.md#习题)

<div data-mb-solution="ch164-ex01-answer" data-mb-for="ch164-ex01">

特征值为
$$
\lambda_{1,2}(s)=\frac{a+b}{2}\mp\frac12\sqrt{(b-a)^2+4s^2|e|^2}.
$$
用 $\sqrt{1+t}=1+t/2+O(t^2)$ 得较小者 $a-s^2|e|^2/(b-a)+O(s^4)$，较大者 $b+s^2|e|^2/(b-a)+O(s^4)$。一阶均为零，两倍二次系数分别是 $2|e|^2/(a-b)$ 与 $2|e|^2/(b-a)$，恰为 (164.1)。二阶改变把两个特征值互相推离，且和不变。

</div>

<div data-mb-solution="ch164-ex02-answer" data-mb-for="ch164-ex02">

每对 $i,j$ 在求和中贡献 $(\lambda_i-\lambda_j)^{-1}+(\lambda_j-\lambda_i)^{-1}=0$，所以
$$
d\bar\lambda=\frac{\sqrt{2/\beta}}n\sum_i dB_i=\sqrt{\frac{2}{\beta n}}d\bar B,
$$
其中 $\bar B=n^{-1/2}\sum_iB_i$ 是标准布朗运动。给定确定性初值，时刻 $t$ 质心严格服从 $N(\bar\lambda(0),2t/(\beta n))$。成对漂移对两个谱点方向相反而大小相等，只改变距离，不移动质心；矩阵情形下这一质心就是归一化迹。

</div>

<div data-mb-solution="ch164-ex03-answer" data-mb-for="ch164-ex03">

令 $g=\lambda_2-\lambda_1>0$，两噪声差为 $\sqrt2$ 倍的独立标准布朗运动，故 $dg=2dB/\sqrt\beta+2dt/g$。令 $R=\sqrt\beta g/2$，得到
$$
dR=dB+\frac{\beta}{2R}dt .
$$
按标准 Bessel SDE 的维数参数定义 $dR=dB+(d-1)dt/(2R)$，这里 $d=\beta+1$。所以 $\beta\ge1$ 对应 $d\ge2$，从非零初值的 Bessel 在这些维数下不达零；这与定理 164.3 相容，且定理本身已经在任意粒子数下证明这一不碰撞性质。

</div>

<div data-mb-solution="ch164-ex04-answer" data-mb-for="ch164-ex04">

代入 $(-1,0,2)$ 得 $s_1=-1-1/3=-4/3$、$s_2=1-1/2=1/2$、$s_3=1/3+1/2=5/6$。故平方和 $16/9+1/4+25/36=49/18$。右侧的三个间隔绝对值为 $1,2,3$，所以 $2(1+1/4+1/9)=49/18$，完全相等。这个交叉项抵消不是仅在等距三点上发生，证明使用了任意三个不同实数的通分恒等式。

</div>

<div data-mb-solution="ch164-ex05-answer" data-mb-for="ch164-ex05">

Hermitian 情形有 $n$ 个方差 $t$ 的独立对角元、$n(n-1)/2$ 个均方模 $t$ 的独立上三角元。迹平方 $\operatorname{Tr}H_t^2=\|H_t\|_F^2$ 中每个非对角模平方算两次，且初值与零均值噪声的交叉期望为零。故期望为 $S_0+nt+n(n-1)t=S_0+n^2 t$，与 (164.3) 的 $\beta=2$ 漂移一致。实对称情形对角元方差为 $2t$，其他相同，故期望 $S_0+(2n+n(n-1))t=S_0+n(n+1)t$，正是 $\beta=1$ 的公式。

</div>

## 第一百六十五章

[返回本章习题](165_dyson_doob_transform_heat_kernel_ou_equilibrium.md#习题)

<div data-mb-solution="ch165-ex01-answer" data-mb-for="ch165-ex01">

记 $g=x_2-x_1$、$r=y_2-y_1$，二者为正。反配对的 Gaussian 指数平方差为 $(x_1-y_2)^2+(x_2-y_1)^2-(x_1-y_1)^2-(x_2-y_2)^2=2gr$，所以
$$
q_t^0(x,y)=p_t(x_1,y_1)p_t(x_2,y_2)(1-e^{-gr/t}).
$$
在内部 $g,r>0$ 时因子严格正，当 $x_1=x_2$ 或 $y_1=y_2$ 时因子为零，验证了吸收边界的形状。它不是两个互相独立热核简单相乘，而是减去了交换端点对应的反射项。

</div>

<div data-mb-solution="ch165-ex02-answer" data-mb-for="ch165-ex02">

设 $a=x_2-x_1,b=x_3-x_2$，则 $h=ab(a+b)=a^2b+ab^2$，且 $\partial_{x_1}=-\partial_a$、$\partial_{x_2}=\partial_a-\partial_b$、$\partial_{x_3}=\partial_b$。故 Laplacian 等于 $2(\partial_a^2+\partial_b^2-\partial_a\partial_b)$。代入 $\partial_a^2h=2b$、$\partial_b^2h=2a$、$\partial_a\partial_bh=2a+2b$，得到零。这里以差坐标运算保留了原 Euclidean Laplacian 的交叉项，不能误用差坐标中独立的 Laplacian。

</div>

<div data-mb-solution="ch165-ex03-answer" data-mb-for="ch165-ex03">

记初始质心 $c_x=(x_1+x_2)/2$、末端质心 $c_y=(y_1+y_2)/2$。换元 $(y_1,y_2)=(c_y-r/2,c_y+r/2)$ 的 Jacobian 绝对值为一。顺配对平方和是 $2(c_x-c_y)^2+(r-g)^2/2$，反配对平方和则为 $2(c_x-c_y)^2+(r+g)^2/2$。将 (165.1) 乘 $h(y)/h(x)=r/g$，在 $c_y\in\mathbb R$ 积分（Gaussian 因子积分为 $\sqrt{\pi t}$），得距离转移密度
$$
\frac{r}{g\sqrt{4\pi t}}\left[e^{-(r-g)^2/(4t)}-e^{-(r+g)^2/(4t)}\right],\qquad r>0 .
$$
它积分为一（也由整体转移律的归一化保证），是三维 Bessel 距离过程乘 $\sqrt2$ 的转移核。这与习题 164.3 在 $\beta=2$ 的结论一致。

</div>

<div data-mb-solution="ch165-ex04-answer" data-mb-for="ch165-ex04">

束缚方程使 (164.3) 的平方半径漂移再减去 $S_tdt$，故 $dS_t=2\sum_i\lambda_i dB_i+(n^2-S_t)dt$。为合法取期望，可直接使用定理 165.4 的矩阵 OU 表示：$H_t=e^{-t/2}H_0$ 加上各迹正交坐标方差 $1-e^{-t}$ 的中心 Gaussian，维数为 $n^2$，交叉期望为零。因此 $ES_t=e^{-t}S_0+n^2(1-e^{-t})$，也确实满足取期望后的标量微分方程。长期极限为 $n^2$，正是 (165.6) 对应的标准 GUE 矩阵所有 $n^2$ 个实正交坐标平方和的期望。

</div>

<div data-mb-solution="ch165-ex05-answer" data-mb-for="ch165-ex05">

$n=1$ 时 $h=1$（空积），$d=0$，序室是实轴，没有碰撞边界。因此 (165.3) 化为标准一维布朗热核 $p_t$，(165.5) 化为一维 OU 核 $p_t^{\rm OU}$，(165.6) 是 $N(0,1)$ 的密度 $(2\pi)^{-1/2}e^{-x^2/2}$。这正与一个一维 OU 过程 $dX=dB-Xdt/2$ 的显式解一致，没有任何排斥漂移项或路径权重改变。

</div>

## 第一百六十六章

[返回本章习题](166_dyson_ou_general_beta_reversibility_contraction.md#习题)

<div data-mb-solution="ch166-ex01-answer" data-mb-for="ch166-ex01">

令 $c=n^{-1}\sum_iX_i$，成对排斥相加为零，得到
$$
dc=\sqrt{2/(\beta n)}dB-\tfrac12 cdt .
$$
其解是 $c_t=e^{-t/2}c_0+\sqrt{2/(\beta n)}\int_0^t e^{-(t-s)/2}dB_s$，从确定性初值的均值 $e^{-t/2}c_0$、方差 $2(1-e^{-t})/(\beta n)$。唯一不变律为中心正态，方差 $2/(\beta n)$。沿整体平移的方向，所有间隔不变，排斥漂移完全相同，只剩质心束缚的线性衰减。

</div>

<div data-mb-solution="ch166-ex02-answer" data-mb-for="ch166-ex02">

换元 $x_1=c-r/2,x_2=c+r/2$ 的实 Jacobian 为一，且 $h=r$、$|x|^2=2c^2+r^2/2$。所以联合密度正比于 $e^{-\beta c^2/2} r^\beta e^{-\beta r^2/8}\mathbf1_{r>0}$，两个因子各自可归一，故质心与间距独立。质心为 $N(0,1/\beta)$；记 $q=(\beta+1)/2,\ell=\beta/8$，间距的密度为 $2\ell^q r^\beta e^{-\ell r^2}/\Gamma(q)$。令 $s=r^2$，密度变为 $\ell^q s^{q-1}e^{-\ell s}/\Gamma(q)$，即 shape $q$、rate $\ell$ 的 Gamma 分布。这正与间距 Bessel 加线性束缚的方程相符。

</div>

<div data-mb-solution="ch166-ex03-answer" data-mb-for="ch166-ex03">

$n=1$ 时 $U(x)=-\beta x^2/8+\text{常数}$，故 $U'= -\beta x/4,U''=-\beta/4$，$\sigma^2/2=1/\beta$ 给
$$
V(x)=-1/4+\beta x^2/16.
$$
平衡密度为 $e^{-\beta x^2/4}$ 归一化后的 $N(0,2/\beta)$。势函数在零点严格负，但在 (166.5) 中 $e^{-\int Vdt}$ 仍为正。反时间证明只需要该积分在时间反转下不变，并要求所用的局部区域内有界以合法构造路径权重，不要求 $V\ge0$。

</div>

<div data-mb-solution="ch166-ex04-answer" data-mb-for="ch166-ex04">

若 $X$ 从 $x$ 出发，设 $Y_i(t)=X_i(t)+ce^{-t/2}$。所有间隔满足 $Y_i-Y_j=X_i-X_j$，且加入的平移微分为 $-ce^{-t/2}dt/2$，因此 $dY_i$ 正好满足相同布朗驱动及初值 $y$ 的 (166.1)。由全局强唯一性，这就是实际的 $Y$。所以 $|Y_t-X_t|^2=n c^2e^{-t}=e^{-t}|y-x|^2$，当 $c\ne0$ 每时刻取等。因而对于所有初值普适的无额外条件平方距离收缩指数不能大于 1。

</div>

<div data-mb-solution="ch166-ex05-answer" data-mb-for="ch166-ex05">

令 $Y_0\sim\pi_\beta$，与固定的 $X_0=x$ 用同一布朗驱动，$Y_t$ 仍处于平衡。若 $f$ 的 Lipschitz 常数为 $L$，则
$$
|P_tf(x)-\pi_\beta(f)|\le L E|X_t-Y_t|\le Le^{-t/2}(E|x-Y_0|^2)^{1/2}
\le Le^{-t/2}\left(|x|+\left(\int |y|^2\pi_\beta(y)dy\right)^{1/2}\right).
$$
第一式用共同耦合，第二式由路径收缩加 Cauchy–Schwarz，最后一式是 $L^2$ 三角不等式。平衡二阶矩有限，故这个指数上界对所有 Lipschitz 测试函数成立；不需要测试函数本身有界，只要其至多线性增长。

</div>

## 第一百六十七章

[返回本章习题](167_dyson_empirical_moment_hierarchy_semicircle_flow.md#习题)

<div data-mb-solution="ch167-ex01-answer" data-mb-for="ch167-ex01">

取 $k=2$、$m_0=1$，得到
$$
dm_2=dM_2+(-m_2+c_n)dt,\qquad c_n=1+\frac{2/\beta-1}{n}.
$$
由平方矩的有限时间界及 (167.4)（此处只需二阶矩控制），$M_2$ 是平方可积零均值鞅。故取期望并解线性方程，$Em_2(t)=e^{-t}m_2(0)+c_n(1-e^{-t})$。平衡后期望为 $c_n$，也可由 (164.3) 加束缚漂移时原平方半径的恒定项 $2n/\beta+n(n-1)$ 除以 $n^2$ 核对。当 $\beta=2$ 时常数恰为 1，其他 β 有精确 $1/n$ 修正。

</div>

<div data-mb-solution="ch167-ex02-answer" data-mb-for="ch167-ex02">

取 $k=3$，二重矩和是 $2m_1$，故漂移为
$$
-\tfrac32m_3+3m_1+\tfrac6n(1/\beta-1/2)m_1 .
$$
取 $k=4$，二重矩和为 $2m_2+m_1^2$，故漂移是
$$
-2m_4+4m_2+2m_1^2+\tfrac{12}{n}(1/\beta-1/2)m_2 .
$$
可见奇数阶在这一例中由更低奇数阶 $m_1$ 驱动；偶数阶则即使 $m_1=0$ 仍受偶数阶低阶矩驱动。但随机有限维的 $m_1,m_3$ 不因其初始为零就在全部时刻保持零，因为仍有鞅项。

</div>

<div data-mb-solution="ch167-ex03-answer" data-mb-for="ch167-ex03">

初始矩 $a_1(0)=c,a_2(0)=c^2$，而定理 167.3 给 $a_1'= -a_1/2$、$a_2'=-a_2+1$，故
$$
a_1(t)=ce^{-t/2},\quad a_2(t)=c^2e^{-t}+1-e^{-t},\quad a_2(t)-a_1(t)^2=1-e^{-t}.
$$
前两式确定极限中心衰减和二阶展宽；中心化的二阶矩不依赖初始平移 $c$。这与第 166 章的整体平移路径公式吻合，并没有仅凭这两个矩确定整个谱律形状。

</div>

<div data-mb-solution="ch167-ex04-answer" data-mb-for="ch167-ex04">

$C_1=1,C_2=2,C_3=5$，记 $v=1-e^{-t}$。所以 $a_4=2v^2$、$a_6=5v^3$，其导数分别为 $4v(1-v)$、$15v^2(1-v)$。利用零奇数矩和 $a_2=v$，方程 (167.5) 对 $k=4$ 的右侧为 $-2a_4+4a_2=-4v^2+4v$；对 $k=6$ 为 $-3a_6+3(2a_4+a_2^2)=-15v^3+15v^2$，分别与上述导数一致。两偶数矩初值都为零，故确为各阶的递推解。

</div>

<div data-mb-solution="ch167-ex05-answer" data-mb-for="ch167-ex05">

初始四阶矩 $m_4(0)\le C^4$，由引理 167.2 有 $\sup_{n,t\le T}E m_4(t)\le K_{T,C,\beta}$。根据 (167.2)，$E\langle M_3\rangle_T=18/(\beta n^2)\int_0^T Em_4(s)ds\le18TK_{T,C,\beta}/(\beta n^2)$。Doob 的 $L^2$ 最大不等式和 Markov 不等式给
$$
\Pr(\sup_{t\le T}|M_3(t)|\ge\varepsilon)\le72TK_{T,C,\beta}/(\beta n^2\varepsilon^2).
$$
谱间隔的奇异分母只存在于原坐标漂移，在经验矩方程中已按每对粒子精确相消为多项式；鞅的二次变差也只含四阶矩，因此这个界不需要逐对求谱间距的概率尾。

</div>

## 第一百六十八章

[返回本章习题](168_dyson_resolvent_characteristics_weak_initial_data.md#习题)

<div data-mb-solution="ch168-ex01-answer" data-mb-for="ch168-ex01">

此时 $G_0(w)=1/(w-a)$，故 (168.3) 为 $g=1/(z-a-tg)$，即 $tg^2-(z-a)g+1=0$。当 $t>0$ 时选 $g=(z-a-\sqrt{(z-a)^2-4t})/(2t)$，其中平方根是上半平面内、在无穷虚轴渐近于 $z-a$ 的解析分支；这一选择给负虚部及概率测度归一，另一根不满足无穷远归一。由 Stieltjes 反演，密度是 $(2\pi t)^{-1}\sqrt{(4t-(x-a)^2)_+}$，即中心 $a$、方差 $t$ 的半圆律。$t=0$ 时直接为 $\delta_a$ 的变换。

</div>

<div data-mb-solution="ch168-ex02-answer" data-mb-for="ch168-ex02">

对于 $\operatorname{Im}z>0$，以积分变量 $x$ 的下半平面半圆闭合围道，函数 $[\pi(z-x)(1+x^2)]^{-1}$ 只有下半平面极点 $x=-i$，其留数为 $1/[\pi(z+i)(-2i)]$。半圆弧积分趋零（有理函数衰减为三次倒数），闭合方向顺时针，所以实积分为 $1/(z+i)$。将此代入 (168.3)，得 $g=1/(z+i-tg)$，即 $tg^2-(z+i)g+1=0$，用命题 168.2 的负虚部分支。这种初始测度甚至没有有限二阶矩，不能从第 167 章的所有幂矩收敛条件得到结论，而第 168 章的有界 resolvent 仍完全适用。

</div>

<div data-mb-solution="ch168-ex03-answer" data-mb-for="ch168-ex03">

定义全纯映射 $F(w)=w+tG_0(w)$，$F'(w)=1+tG_0'(w)$。在目标 $w$ 处由命题 168.2 的虚部恒等式，$|tG_0'(w)|\le t\int |w-x|^{-2}\mu_0(dx)<1$，因此 $F'(w)\ne0$。复解析逆函数定理给附近的解析局部逆，由上半平面解唯一性，它就是 $w(t,z)$。对 $F(w(t,z))=z$ 微分即得 $\partial_z w=1/(1+tG_0'(w))$。当 $t=0$ 时直接为 1。

</div>

<div data-mb-solution="ch168-ex04-answer" data-mb-for="ch168-ex04">

由 (168.4)、$|a+b+c|^2\le3(|a|^2+|b|^2+|c|^2)$ 及其中的鞅二阶最大界，
$$
E|G_n(t,z)-g(t,z)|^2\le
\frac{3e^{2t/\eta^2}}{n^2}\left(C^2+\frac{8t}{\beta\eta^4}+
\frac{4t^2|1/\beta-1/2|^2}{\eta^6}\right).
$$
因此固定目标位置和时间的均方误差为 $O(n^{-2})$（均方根误差 $O(n^{-1})$）。这个推论要求初始变换的对应速率；一般初始弱收敛只保证初始项趋零。另外 $\eta$ 的分母及指数明确说明它并非任意微观虚部下的统一局域律估计。

</div>

<div data-mb-solution="ch168-ex05-answer" data-mb-for="ch168-ex05">

对每个实 $x$ 有 $|z-x|\ge\operatorname{Im}z$，故积分取绝对值给 $|G_\nu(z)|\le1/\operatorname{Im}z$。但在一个固定上半平面点的变换收敛不是概率测度不逃向无穷的保证；例如 $\nu_n=\delta_n$ 在每个固定 $z$ 的变换都趋零，而序列不紧，零函数不是概率测度的 Stieltjes 变换。在推论 168.4 中 $iyg(t,iy)\to1$ 由初始概率测度及特征线得到，保证无穷虚轴的质量归一；配合对虚轴的一点点收敛和尾概率不等式，排除了质量流向无穷的失败。

</div>

## 第一百六十九章

[返回本章习题](169_dyson_hydrodynamic_semigroup_wasserstein_equilibrium.md#习题)

<div data-mb-solution="ch169-ex01-answer" data-mb-for="ch169-ex01">

由 (169.4)，$a=e^{-t/2},b=1-e^{-t}$ 时 $g=1/(z-ac-bg)$，即 $bg^2-(z-ac)g+1=0$。当 $t>0$，由习题 168.1 的分支和 Stieltjes 反演得中心 $ac$、方差 $b$ 的半圆律，均值为 $e^{-t/2}c$，半圆支持左右端点 $ac\pm2\sqrt b$。$t=0$ 的极限就是 $\delta_c$（半径零）。

</div>

<div data-mb-solution="ch169-ex02-answer" data-mb-for="ch169-ex02">

因为 $\sigma_v=H_v\delta_0$，由 (169.1) 得 $H_t\sigma_v=H_{v+t}\delta_0=\sigma_{v+t}$。其变换 $g$ 唯一满足 $(v+t)g^2-zg+1=0$ 且虚部负、概率质量为一；这个结论也能把 $G_v(w)=1/(w-vG_v(w))$ 代入 $g=G_v(z-tg)$ 直接核对。由 (169.3)，束缚流将方差 $v+(e^t-1)$ 乘 $e^{-t}$，得 $e^{-t}v+1-e^{-t}$，满足两个时间先后复合的递推且固定点为 $v=1$。

</div>

<div data-mb-solution="ch169-ex03-answer" data-mb-for="ch169-ex03">

令 $m_2=\int x^2\mu(dx)$。由 $Q_t\delta_0=\sigma_{1-e^{-t}}$ 及收缩定理，
$$
W_2(Q_t\mu,\sigma_1)\le e^{-t/2}W_2(\mu,\delta_0)+W_2(\sigma_{1-e^{-t}},\sigma_1)
=e^{-t/2}\sqrt{m_2}+1-\sqrt{1-e^{-t}}.
$$
最后一个等式来自同一标准半圆变量 $S$ 的比例耦合 $(\sqrt{1-e^{-t}}S,S)$，其距离平方为 $(1-\sqrt{1-e^{-t}})^2$，该耦合由共同分位函数最优；也可用 $L^2$ 反三角不等式给匹配下界。这一上界随 $t\to\infty$ 趋零。

</div>

<div data-mb-solution="ch169-ex04-answer" data-mb-for="ch169-ex04">

记 $T_c$ 为平移 $c$。有 $G_{T_c\nu}(z)=G_\nu(z-c)$，把其代入 (168.3) 且用唯一性可得 $H_t(T_c\nu)=T_c H_t\nu$。再由 $D_a T_c=T_{ac}D_a$ 及 $Q_t\sigma_1=\sigma_1$，得到 $Q_t(T_c\sigma_1)=T_{e^{-t/2}c}\sigma_1$。任意有限二阶矩测度和平移后的同一测度之间，直接平移耦合给距离至多 $|c|$；任意耦合的均值差为 $c$，Cauchy–Schwarz 给其平方成本至少 $c^2$。故实际距离等于 $|c|$，演化后为 $e^{-t/2}|c|$，(169.6) 正好取等。

</div>

<div data-mb-solution="ch169-ex05-answer" data-mb-for="ch169-ex05">

设 $Q_{t_0}\mu=\mu$ 且 $t_0>0$。由有限二阶矩，$d=W_2(\mu,\sigma_1)$ 有限。应用 (169.6) 得 $d\le e^{-t_0/2}d$，由于指数严格小于 1，只能 $d=0$，所以 $\mu=\sigma_1$。半圆律本身是每个时间的固定点，因此没有有限二阶矩类中的其他周期轨道。这一论证不依赖周期 $t_0$ 属于整数时间网格。

</div>

## 第一百七十章

[返回本章习题](170_dyson_ou_hermite_slater_spectral_gap.md#习题)

<div data-mb-solution="ch170-ex01-answer" data-mb-for="ch170-ex01">

读出生成函数系数有 $\varphi_0=1,\varphi_1=x,\varphi_2=(x^2-1)/\sqrt2,\varphi_3=(x^3-3x)/\sqrt6$。若 $Y_t=e^{-t/2}x+\sqrt{1-e^{-t}}Z$，则 $E_xY_t^2=e^{-t}x^2+1-e^{-t}$。故 $T_t\varphi_2=(E_xY_t^2-1)/\sqrt2=e^{-t}(x^2-1)/\sqrt2=e^{-t}\varphi_2$，特征值正与 (170.2) 取 $k=2$ 一致。

</div>

<div data-mb-solution="ch170-ex02-answer" data-mb-for="ch170-ex02">

$D_0=\det[1,x_i]=x_2-x_1$，$D_{(0,2)}=(x_2^2-x_1^2)/\sqrt2=(x_2-x_1)(x_1+x_2)/\sqrt2$。故 $F_{(0,2)}=(x_1+x_2)/\sqrt2$，由命题 170.2 和 (170.4)，它与常数正交且范数为一。其特征值 $E=0+2-1=1$ 对应 $P_tF=e^{-t/2}F$。从矩阵的 Brownian OU 迹为两个独立标量 OU 的和，也可独立核对平衡均值零、归一化方差一及同一衰减因子。

</div>

<div data-mb-solution="ch170-ex03-answer" data-mb-for="ch170-ex03">

将 $D_0(x)$ 的行列式展开为各置换乘积，每个乘积恰使用各个坐标一次，所以 $(\sum_i x_i)D_0(x)$ 等于逐列把 $\varphi_a$ 替换为 $x\varphi_a$ 所得行列式之和。由 (170.1)，替换为 $\varphi_{a+1}$ 或 $\varphi_{a-1}$ 若指标仍在 $0,\ldots,n-1$ 且不等于 $a$，则出现重复列，行列式为零。低于零的项系数为零；唯一越界的是 $a=n-1$ 替换为 $n$，系数 $\sqrt n$，且已经在末列。故 $(\sum_i x_i)D_0=\sqrt n D_{(0,\ldots,n-2,n)}$，除以 $\sqrt nD_0$ 即得结论。

</div>

<div data-mb-solution="ch170-ex04-answer" data-mb-for="ch170-ex04">

记增量 $l_j=k_j-(j-1)$，它们是非负且非减的整数，$E_K=\sum_j l_j$。当总和为 2、$n\ge2$ 时，只有从末尾增加两格 $(l_{n-1},l_n)=(0,2)$ 或末两位各增一格 $(1,1)$ 两种。对应指标列为 $(0,1,\ldots,n-2,n+1)$ 和 $(0,1,\ldots,n-3,n-1,n)$（$n=2$ 时后一列为 $(1,2)$，前缀为空）。它们的特征衰减因子均为 $e^{-t}$。当 $n=1$ 只有 $k_1=2$，所以该能级只有一个模式。

</div>

<div data-mb-solution="ch170-ex05-answer" data-mb-for="ch170-ex05">

常数恰为 $E_K=0$ 的基函数，归一化迹由习题 170.3 是唯一的 $E_K=1$ 模式。因此假设意味着 $f$ 的基展开只包含 $E_K\ge2$。由 Parseval 和 (170.5)，
$$
\|P_t f\|^2=\sum_{E_K\ge2} e^{-E_Kt}|\langle f,F_K\rangle|^2\le e^{-2t}\|f\|^2.
$$
即 $\|P_t f\|\le e^{-t}\|f\|$。因为已排除了最慢的非平凡模式，该式的衰减比一般中心函数在 (170.6) 的 $e^{-t/2}$ 严格更快；若仅知均值为零则不能保证排除这一迹模式。

</div>

## 第一百七十一章

[返回本章习题](171_stationary_dyson_ou_two_time_hermite_covariance.md#习题)

<div data-mb-solution="ch171-ex01-answer" data-mb-for="ch171-ex01">

$n=1$ 时 $a=0$，且 $f\varphi_0=H_3=\sqrt6\varphi_3$，故唯一非零跨边界系数 $c_{30}=\sqrt6$，(171.2) 给协方差 $6e^{-3t/2}$。也可由一维 $T_t H_3=e^{-3t/2}H_3$ 与 Gaussian 平衡范数平方 $\|H_3\|^2=3!=6$ 直接核对。此时没有成对粒子排斥，但相同的 Hermite 模式机制仍成立。

</div>

<div data-mb-solution="ch171-ex02-answer" data-mb-for="ch171-ex02">

迹 $f=x$ 的非零跨边界系数只在 $b-a=1$，平方迹 $g=x^2$ 的非零系数只在 $b-a=2$。因此 (171.2) 的每个乘积 $c_{ba}(f)c_{ba}(g)$ 都是零，协方差对所有 $t\ge0$ 都为零。但零协方差只说明这两种线性读数不线性相关，并不意味着联合概率律因子化；例如在 $n=1,t=0$，两个读数分别是标准正态 $X$ 和 $X^2$，显然存在确定性函数关系而不独立。

</div>

<div data-mb-solution="ch171-ex03-answer" data-mb-for="ch171-ex03">

由第 171.3 节的二次递推再左乘 $x$，$\varphi_{a+3}$ 系数为 $\sqrt{(a+1)(a+2)(a+3)}$；$\varphi_{a+1}$ 系数由原 $\varphi_{a+2}$ 的降阶项和原 $\varphi_a$ 的升阶项相加，得到 $(a+2)\sqrt{a+1}+(2a+1)\sqrt{a+1}=3(a+1)\sqrt{a+1}$。其他项仅含 $\varphi_{a-1}$ 与 $\varphi_{a-3}$，不能跨到 $b\ge n$。升一级仅 $a=n-1$ 可行，系数平方为 $9n^3$；升三级可行的 $a$ 为 $\max(0,n-3),\ldots,n-1$。故二时刻协方差为
$$
9n^3e^{-t/2}+
e^{-3t/2}\sum_{a=\max(0,n-3)}^{n-1}(a+1)(a+2)(a+3).
$$
求和对 $n\ge3$ 为 $3n^3+3n$，且 $n=1,2$ 的和分别为 $6,30$，亦满足同一表达式。平方系数之和来自各不相同的正交模式，不应在求和前相加系数。

</div>

<div data-mb-solution="ch171-ex04-answer" data-mb-for="ch171-ex04">

用未缩放的 $x$ 表示该测试函数是 $x^3/n^{3/2}-3x/\sqrt n$。在 $a=n-1,b=n$ 的升一级跃迁，两个系数分别为 $3n^{3/2}/n^{3/2}=3$ 和 $-3\sqrt n/\sqrt n=-3$，故精确相消。余下的只有升三级的跨边界项，按上一题其系数平方和是 $(3n^3+3n)/n^3=3+3/n^2$。因此任意有限 $n$ 的协方差为 $(3+3/n^2)e^{-3t/2}$，极限为 $3e^{-3t/2}$。取这个多项式组合的意义是去掉最慢的迹模式，只保留更高的特征位移，而不是让整个三次统计变为零。

</div>

<div data-mb-solution="ch171-ex05-answer" data-mb-for="ch171-ex05">

唯一的 $b-a=1$ 项是 $a=n-1,b=n$，由假设为零。其余指数均满足 $e^{-(b-a)t/2}\le e^{-t}$，所以 (171.2) 取 $f=g$ 后逐项放大给 $\operatorname{Cov}\le e^{-t}\sum_{a<n,b\ge n}c_{ba}(f)^2=e^{-t}\operatorname{Var}_\pi A_f$。当 $t>0$ 且方差正时，所有满足 $b-a>2$ 的指数严格小于 $e^{-t}$，其权重为非负平方。因此等号当且仅当所有非零跨边界系数都满足 $b-a=2$；平方迹就是例子。$t=0$ 时则总是等号。

</div>

## 第一百七十二章

[返回本章习题](172_stationary_dyson_chebyshev_covariance_modes.md#习题)

<div data-mb-solution="ch172-ex01-answer" data-mb-for="ch172-ex01">

由二项式展开，$(u+u^{-1})^k=\sum_{r=0}^k\binom kr u^{2r-k}$。故若 $|j|\le k$ 且 $j\equiv k\pmod 2$，则 $f_j=\binom k{(k+j)/2}$，其余为零。递推路径要从 $a$ 走 $k$ 步到 $a+j$，须有 $(k+j)/2$ 步向上、$(k-j)/2$ 步向下，这与二项式计数完全相同。当起点在 $n$ 附近且 $k$ 固定，所有路径合法且乘积权重趋一，故该条数恰为跃迁系数极限。

</div>

<div data-mb-solution="ch172-ex02-answer" data-mb-for="ch172-ex02">

$(u+u^{-1})^4=u^4+4u^2+6+4u^{-2}+u^{-4}$，所以正指标系数为 $f_2=4,f_4=1$。由 (172.4)，四次迹的极限自协方差为 $2\cdot4^2 e^{-t}+4e^{-2t}=32e^{-t}+4e^{-2t}$。而 $P_4(y)=y^4-4y^2+2$ 恰消去二阶及常数模式，其协方差极限为 $4e^{-2t}$。因此四次迹不是单一四阶模式，必须先消去较慢的二阶模式。

</div>

<div data-mb-solution="ch172-ex03-answer" data-mb-for="ch172-ex03">

$y^2$ 的正指标 Fourier 系数只有 2 处为 1；$y^4$ 的 2 处系数为 4、4 处系数为 1。代入 (172.4)，唯一共同正指标为 2，得到极限协方差 $2\cdot1\cdot4e^{-t}=8e^{-t}$。$P_4=y^4-4y^2+2$ 的 2 处系数牵制为零，只保留 4 阶，所以与 $y^2$ 的所有时间差极限协方差都为零。这种模式正交性在此只说明协方差，不单独构成独立性的证明。

</div>

<div data-mb-solution="ch172-ex04-answer" data-mb-for="ch172-ex04">

$y$ 的正指标 1 处系数为 1，$y^2$ 的 2 处为 1，而 $y^3$ 的 1 处为 3、3 处为 1。因此总系数 $f_1=4,f_2=1,f_3=1$，其他正指标皆零。由 (172.4)，极限时间协方差为
$$
16e^{-t/2}+2e^{-t}+3e^{-3t/2}.
$$
常数项由 $y^2$ 提供但不影响中心统计。慢模来自所有多项式项共同贡献，不能把各幂的方差分别估计后直接相加而忽略交叉系数。

</div>

<div data-mb-solution="ch172-ex05-answer" data-mb-for="ch172-ex05">

令 $C(t)=\sum_{j\ge1}j e^{-jt/2}f_j^2$。由于 $j<k$ 的项为零且 $t\ge0$，有 $0\le C(t)\le e^{-kt/2}C(0)$。若 $f_k\ne0$，将其首项单列得到
$$
e^{kt/2}C(t)=k f_k^2+\sum_{j>k}j e^{-(j-k)t/2}f_j^2\longrightarrow k f_k^2
$$
因为和是有限的。因此长期首项为 $k f_k^2 e^{-kt/2}$，若没有低阶模式则衰减恰由第一个出现的正指标决定。这里的长期是已经取完大维数协方差极限之后的时间极限。

</div>

## 第一百七十三章

[返回本章习题](173_stationary_dyson_polynomial_fluctuation_gaussian_process.md#习题)

<div data-mb-solution="ch173-ex01-answer" data-mb-for="ch173-ex01">

用 $a_0=1,a_1=0,a_2=1,a_3=0,a_4=2$，
$$
L=\begin{pmatrix}-1/2&0&0\\0&-1&0\\3&0&-3/2\end{pmatrix},\qquad
\Gamma=\begin{pmatrix}1&0&3\\0&4&0\\3&0&18\end{pmatrix}.
$$
记 $U=Z_3-3Z_1$，其漂移为 $3Z_1-3Z_3/2+3Z_1/2=-(3/2)U$。$U$ 的噪声为 $W_3-3W_1$，与 $W_1$ 的协变差率 $3-3=0$，本身的二次变差率 $18-6\cdot3+9=9$。这正对应 $P_3=y^3-3y$ 的独立平稳 OU 模式，方差 $9/3=3$。

</div>

<div data-mb-solution="ch173-ex02-answer" data-mb-for="ch173-ex02">

$P_2$ 的极限为 $dU=-Udt+2dB$。在平衡，Itô 对 $U^2$ 给方差满足 $0=-2E U^2+4$，所以 $E U^2=2$。显式解 $U_t=e^{-t}U_0+2\int_0^t e^{-(t-s)}dB_s$ 中随机积分独立于 $U_0$，故协方差 $E U_0U_t=2e^{-t}$。与定理 172.2 或 (172.5) 在 $j=k=2$ 的公式完全一致。

</div>

<div data-mb-solution="ch173-ex03-answer" data-mb-for="ch173-ex03">

微分被积函数 $e^{Ls}\Gamma e^{L^Ts}$ 可得 $L e^{Ls}\Gamma e^{L^Ts}+e^{Ls}\Gamma e^{L^Ts}L^T$。由于 $L$ 稳定，积分及导数积分均收敛，故
$$
LS+SL^T=[e^{Ls}\Gamma e^{L^Ts}]_0^\infty=-\Gamma.
$$
若有两个矩阵解，其差 $D$ 满足 $LD+DL^T=0$。因此 $e^{Ls}D e^{L^Ts}$ 对 $s$ 的导数为零，始终等于 $D$；又 $e^{Ls}\to0$，左侧趋零，故 $D=0$。这也给稳定线性系统的平衡协方差唯一性，不需事先假设解正定。

</div>

<div data-mb-solution="ch173-ex04-answer" data-mb-for="ch173-ex04">

$f=P_2+P_3+2$，常数在中心化中消失。由定理 173.3，它的极限为两个独立的平稳 OU 模式之和，方差分别为 2 和 3，速率为 1 与 $3/2$。所以 $\operatorname{Cov}(U(s),U(t))=2e^{-|t-s|}+3e^{-3|t-s|/2}$。这不是一个非退化平稳一维 OU 的单指数协方差：例如在正时间处其对数导数随时间变化，且长期衰减率为 1、零处右导数比值为 $-(2+9/2)/5=-13/10$，不相同。它虽是 Gaussian 过程，但不能因此视为单一标量 OU。

</div>

<div data-mb-solution="ch173-ex05-answer" data-mb-for="ch173-ex05">

在迹内积正交 Gaussian 坐标 $g_\alpha$ 中，$\partial_{g_\alpha} B=3n^{-1/2}\operatorname{Tr}(H^2E_\alpha)$，所以 $|\nabla B|^2=9m_4$，其平方 $81m_4^2\le81m_8$。第 172.4 节给 $E m_8$ 一致有界，而时刻方差公式亦给 $EB^2\le C$。对多项式 $B^2$ 使用 Gaussian Poincaré，得到 $E B^4-(EB^2)^2\le4 E B^2|\nabla B|^2\le4(E B^4)^{1/2}(E|\nabla B|^4)^{1/2}$。令 $r=(EB^4)^{1/2}$，便有 $r^2\le C^2+C'r$，从二次不等式得 $r$ 一致有界。因此在两个固定时间 $s,t$，中心统计的乘积平方期望由 Cauchy–Schwarz 控制：$E|B(s)B(t)|^2\le(E B(s)^4 E B(t)^4)^{1/2}$ 一致有界。故乘积一致可积，在联合分布收敛时其期望也收敛，正是协方差传递需要的步骤。

</div>

## 第一百七十四章

[返回本章习题](174_general_beta_dyson_poincare_stationary_mean_bias.md#习题)

<div data-mb-solution="ch174-ex01-answer" data-mb-for="ch174-ex01">

令 $S=\sum_i x_i$，所有成对排斥漂移在求和时相消，且布朗项为 $\sqrt{2/\beta}\,dB$（$B=n^{-1/2}\sum_i B_i$ 标准布朗），故 $dS=\sqrt{2/\beta}dB-Sdt/2$。其平衡方差为 $2/\beta$。另一方面 $\nabla S=(1,\ldots,1)$，梯度平方恒为 $n$，所以 (174.3) 的右端是 $(2/(\beta n))n=2/\beta$。该线性函数已经达到等号，证明归一尺度上的 Poincaré 常数 $2/(\beta n)$ 不能再缩小。

</div>

<div data-mb-solution="ch174-ex02-answer" data-mb-for="ch174-ex02">

取 $k=2$，(174.4) 给 $a_{2,n}=1+\alpha/n$。取 $k=4$ 则
$$
a_{4,n}=2a_{2,n}+E m_1^2+(3\alpha/n)a_{2,n}.
$$
由习题 174.1，$Em_1^2=2/(\beta n^2)$（因为 $m_1=S/n$ 且平衡均值为零），代入得精确式 $a_{4,n}=2+5\alpha/n+(3\alpha^2+2/\beta)/n^2$。所以首阶偏差为 $5\alpha/n$，与 (174.7) 的 $\frac\alpha{2n}(16-6)$ 一致。这一计算还展示了经验矩之间的协方差在二阶余项中可产生实际贡献。

</div>

<div data-mb-solution="ch174-ex03-answer" data-mb-for="ch174-ex03">

六阶半圆矩 $C_3=5$，由 (174.7) 有 $n(a_{6,n}-5)\to(\alpha/2)(64-20)=22\alpha$。β=1 时 $\alpha=1$，所以偏差极限为 $22$；β=4 时 $\alpha=-1/2$，所以偏差极限为 $-11$。符号由 (167.1) 的 $1/\beta-1/2$ 有限维修正决定，因此尽管经验谱的主阶均为标准半圆律，未除以 $n$ 的迹均值可能在半圆预测之上或之下。

</div>

<div data-mb-solution="ch174-ex04-answer" data-mb-for="ch174-ex04">

标准半圆矩给 $\int P_4d\sigma_1=2-4+2=0$。由 (174.7)，$n a_{4,n}=2n+5\alpha+O(n^{-1})$，$n a_{2,n}=n+\alpha$，所以
$$
E F_{P_4}=n(a_{4,n}-4a_{2,n}+2)=\alpha+O(n^{-1})\to\alpha .
$$
另一方面 $P_4(2)=P_4(-2)=2$，反正弦平均 $\int P_4d\omega=0$（由 Chebyshev 三角表示）。故 (174.8) 同样给 $\alpha(4/4-0)=\alpha$，二者相符。

</div>

<div data-mb-solution="ch174-ex05-answer" data-mb-for="ch174-ex05">

$\nabla B=(4x_i^3)_i$，故 $|\nabla B|^2=16n m_6$，而 $|\nabla B|^4\le256n^2m_{12}$（经验 Cauchy–Schwarz）。应用 (174.3) 到 $B^2$：
$$
E B^4\le(EB^2)^2+\frac{128}{\beta}(EB^4)^{1/2}(E m_{12})^{1/2}.
$$
第 174.3 节给 $EB^2$ 及 $Em_{12}$ 的统一上界，所以解关于 $(EB^4)^{1/2}$ 的二次不等式，得到四阶矩统一有界。所需的最高经验偶数矩界为十二阶，二阶中心迹方差由六阶矩控制即已足够。

</div>

## 第一百七十五章

[返回本章习题](175_general_beta_dyson_dynamic_chebyshev_gaussian_limit.md#习题)

<div data-mb-solution="ch175-ex01-answer" data-mb-for="ch175-ex01">

令 $S=\sum_i x_i$，由求和时成对排斥相消，
$$
dS=-\tfrac12Sdt+\sqrt{2/\beta}dB.
$$
平衡下 $S$ 本身就是中心统计，方差 $2/\beta$，而 $S_t=e^{-t/2}S_0+\sqrt{2/\beta}\int_0^t e^{-(t-s)/2}dB_s$，因此时间差 $t$ 的协方差为 $(2/\beta)e^{-t/2}$。这对每个有限 $n$ 均成立，正好与 (175.5) 的 $k=1$ 极限模式相同；并非只在 $n\to\infty$ 后成立。

</div>

<div data-mb-solution="ch175-ex02-answer" data-mb-for="ch175-ex02">

β=1 给 $\alpha=1$。由 (175.6)，$P_2,P_3,P_4$ 三个半圆中心的极限均值分别为 $1,0,1$；由 (175.5)，方差分别为 $4,6,8$，对任意 $s,t$ 的自协方差依次为
$$
4e^{-|t-s|},\quad6e^{-3|t-s|/2},\quad8e^{-2|t-s|}.
$$
作为联合 Gaussian 过程，不同模式在全部交叉时刻的协方差均为零，所以任意有限组不同模式的过程彼此独立（各自的路径内部仍有非零时间相关）。均值平移不会改变独立性。

</div>

<div data-mb-solution="ch175-ex03-answer" data-mb-for="ch175-ex03">

$x^4=P_4+4P_2+6$，减去半圆中心后，其极限为 $\widehat C_4+4\widehat C_2$。两模式独立，且均值皆为 $\alpha$，故总均值为 $5\alpha$，符合 (174.7) 的四阶偏差。由各 OU 协方差，时间差 $t\ge0$ 的协方差为
$$
(8/\beta)e^{-2t}+16(4/\beta)e^{-t}=\frac2\beta(4e^{-2t}+32e^{-t}).
$$
$t=0$ 给方差 $72/\beta$。这与 Laurent 系数法对 $x^4$ 取 $f_2=4,f_4=1$ 的计算相同。

</div>

<div data-mb-solution="ch175-ex04-answer" data-mb-for="ch175-ex04">

$k=3$ 时无均值偏差。β=1 的平衡方差为 $6$，β=4 的为 $3/2$，所以方差比为 4。由 (175.5) 两者都具有回归率 $3/2$，故将 β=1 的中心极限过程乘 $1/2$ 即与 β=4 的过程同律（反向乘 2）。缩放改变噪声和方差，但不会改变时间指数中的 $3/2$。

</div>

<div data-mb-solution="ch175-ex05-answer" data-mb-for="ch175-ex05">

从 (167.1) 减去实际平衡均值后，β 相关的额外项严格是
$$
\frac{k(k-1)}n(1/\beta-1/2)Z_{k-2,n}dt .
$$
尽管该中心方程修正在固定阶极限中消失，它原先对未中心经验矩的作用已产生首阶均值偏差。最低非零的是二阶：由 (174.4)，$a_{2,n}=1+\alpha/n$ 精确成立，所以相对于半圆均值 $n$，平方迹的期望偏差恰为 $\alpha=2/\beta-1$。当 β 不等于 2 时若不减去这一实际均值，所得波动极限就有非零均值；β=2 时此项当然为零。迹的一阶均值由对称性精确为零。

</div>

## 第一百七十六章

[返回本章习题](176_reversible_dyson_forward_backward_martingale_maximal_bound.md#习题)

<div data-mb-solution="ch176-ex01-answer" data-mb-for="ch176-ex01">

取 $f'=2u,f''=2$，第一项 $(\beta n)^{-1}\sum_i2=2/\beta$，每个无序对的差商恰为 2，共 $n(n-1)/2$ 对，故第二项为 $n-1$，最后一项为 $-F_f$。所以 $\mathcal L F_f=n+2/\beta-1-F_f$。除以 $n$，就是归一经验二阶矩的漂移 $1+(2/\beta-1)/n-m_2$，与 (167.1) 一致。这一核对也体现差商消去谱间隔的精确作用。

</div>

<div data-mb-solution="ch176-ex02-answer" data-mb-for="ch176-ex02">

此时 $f'=1$，由 (176.4) 得
$E\sup_{0\le t\le T}|C_{f,n}(t)-C_{f,n}(0)|^2\le20T/\beta$。另一方面，迹的精确平衡 SDE 为 $dS=-Sdt/2+\sqrt{2/\beta}dB$，平衡方差 $2/\beta$、时间协方差 $(2/\beta)e^{-T/2}$，故
$$
E|S(T)-S(0)|^2=\frac4\beta(1-e^{-T/2})\le\frac{2T}{\beta}.
$$
最大界没有声称常数最佳，因为它控制的是整段随机最大值而非预先固定的末端。两式都不依赖维数，且小时间的二阶量级均至多线性。

</div>

<div data-mb-solution="ch176-ex03-answer" data-mb-for="ch176-ex03">

平衡过程的两点联合律为 $\pi(dx)P_t(x,dy)$，详细平衡正是 $\pi(dx)P_t(x,dy)=\pi(dy)P_t(y,dx)$。因此 $X(0),X(t)$ 与 $X(t),X(0)$ 具有同样的有序二元联合分布。仅知道单时刻边际均为 $\pi$，只是从该二元测度积分掉任意一个坐标都得到相同测度，并不强制二元测度在交换下相等；例如一个均匀三状态的确定性循环过程可有平衡边际，但一步转移的方向性破坏详细平衡。因此正反时间漂移抵消需要的是后者而非单纯稳态性。

</div>

<div data-mb-solution="ch176-ex04-answer" data-mb-for="ch176-ex04">

令 $h=f-g$，则 $h'=0$ 在整个 $[-2,2]$ 上，且函数及一、二阶导数仍为多项式增长。由 (176.6)，
$$
\limsup_n E\sup_{t\le T}|C_{f,n}(t)-C_{g,n}(t)|^2\le(4+40T)\beta^{-1}\int |h'|^2d\sigma_1=0.
$$
左侧非负，故期望确趋于零。这不同于原函数值必须在支撑上一致：即使相差常数，线性统计的中心化恰好消去该常数。支撑之外的区别对这个固定时间、实际均值中心的过程极限没有影响。

</div>

<div data-mb-solution="ch176-ex05-answer" data-mb-for="ch176-ex05">

$\frac1n\sum_i f'(x_i)^2\le K^2$ 逐路径成立。因此
$$
E\sup_{t\le T}|C_{f,n}(t)|^2\le (4+40T)K^2/\beta.
$$
由平衡性，$[s,s+\delta]$ 上的相对初值路径与 $[0,\delta]$ 上同分布。使用 (176.4) 得 $E\sup_{0\le u\le\delta}|C_{f,n}(s+u)-C_{f,n}(s)|^2\le20\delta K^2/\beta$。这些二阶最大界随单个短区间长度趋零，但若要对随长度增长的所有区间取并集，还需进一步的紧性或逼近论证，不能直接用一次并集界得固定时间段内的模连续性。

</div>

## 第一百七十七章

[返回本章习题](177_smooth_dyson_dynamic_gaussian_limit_derivative_approximation.md#习题)

<div data-mb-solution="ch177-ex01-answer" data-mb-for="ch177-ex01">

$(u+u^{-1})^2=u^2+2+u^{-2}$，正指标 Fourier 系数只有 $f_2=1$。故 (177.1) 左侧为 4；右侧 $\int |2x|^2d\sigma_1=4$，两者相符。由 (177.2)，方差为 $(2/\beta)2=4/\beta$，任意时间差协方差为 $(4/\beta)e^{-|t-s|}$。由于 $x^2=P_2(x)+2$ 且常数在中心化中消失，这正是 (175.5) 的二次 Chebyshev OU 模式。

</div>

<div data-mb-solution="ch177-ex02-answer" data-mb-for="ch177-ex02">

该函数及其前两阶导数都光滑有界，因此满足所有增长条件。因 $f$ 是偶函数，$g(\theta+\pi)=g(\theta)$，改变 Fourier 积分变量 $\theta\mapsto\theta+\pi$ 得 $f_k=(-1)^k f_k$，即所有奇指标系数都为零。故 (177.2) 的自协方差只含 $k=2,4,\ldots$ 的非负项，对 $t\ge0$ 至多 $e^{-t}\operatorname{Var}(V_f(0))$，且由 (177.1) 方差至多 $(2/\beta)\int |f'|^2d\sigma_1$。这是无需显式求 Fourier 系数即可得到的指数上界。

</div>

<div data-mb-solution="ch177-ex03-answer" data-mb-for="ch177-ex03">

因为每个正指标 $k\ge1$，有 $e^{-k|t-s|/2}\le e^{-|t-s|/2}$，所以
$$
|E[V_f(s)V_h(t)]|
\le\frac2\beta e^{-|t-s|/2}\sum_{k\ge1}k |f_k h_k|
\le\frac2\beta e^{-|t-s|/2}
  \left(\sum k^2f_k^2\right)^{1/2}\left(\sum k^2h_k^2\right)^{1/2}.
$$
最后一步使用 Cauchy–Schwarz 和 $k\le k^2$（可先用 $\sum k f_k^2$ 再上界）。由 (177.1) 即得题中所述。该证明同时保证无穷协方差级数绝对收敛。

</div>

<div data-mb-solution="ch177-ex04-answer" data-mb-for="ch177-ex04">

由于谱支撑上的限制相同，函数 $f(2\cos\theta)$ 恰为 $2\cos(3\theta)+c$，故唯一非零正指标系数为 $f_3=1$，$V_f=U_3$，其平衡方差为 $6/\beta$、回归率 $3/2$，协方差为 $(6/\beta)e^{-3|t-s|/2}$。还可直接用习题 176.4：在 $[-2,2]$ 上 $f'$ 与 $P_3'$ 相等，二者中心化谱过程的紧时间最大范数平方期望之差趋零。所以无论在支撑外怎样固定地光滑延拓，只要符合增长假设，都得到这一相同的过程极限。

</div>

<div data-mb-solution="ch177-ex05-answer" data-mb-for="ch177-ex05">

对奇函数限制，$f(2\cos(\theta+\pi))=-f(2\cos\theta)$，这给 $f_k=-(-1)^k f_k$，偶数 $k$ 的系数全部为零；偶函数限制则相反，奇数指标全部为零。因此 (177.2) 中两函数的正指标系数乘积恒零，所有交叉时间的协方差都为零。定理 177.2 已经证明联合 Gaussian 性，故任意有限组时刻的两过程联合向量独立；利用连续路径的 Borel σ-域由稠密可数时刻的坐标生成，整条过程也独立。若没有联合 Gaussian 性，零协方差只是线性正交，并不排斥其他非线性依赖，故有限维原统计的协方差为零不能直接推出该结论。

</div>

## 第一百七十八章

[返回本章习题](178_dyson_dynamic_resolvent_gaussian_analytic_field.md#习题)

<div data-mb-solution="ch178-ex01-answer" data-mb-for="ch178-ex01">

当 $z=iy$ 时，满足负虚部且模小于一的根为
$$
r(iy)=\frac{i}{2}(y-\sqrt{y^2+4})=-\frac{2i}{y+\sqrt{y^2+4}},
\qquad \Delta(iy)=i\sqrt{y^2+4}.
$$
确实 $0<2/(y+\sqrt{y^2+4})<1$，且对应根负虚部。随着 $y\to\infty$，$\sqrt{y^2+4}/y\to1$，所以 $r(iy)\sim-i/y=1/(iy)$，$\Delta(iy)\sim iy$，与上一章的概率变换质量归一及本章的解析分支一致。

</div>

<div data-mb-solution="ch178-ex02-answer" data-mb-for="ch178-ex02">

在 (178.5) 取 $s=t,w=z$，得 $q'=|r(z)|^2$，所以
$$
E|R(t,z)|^2=\frac2\beta\frac{|r(z)|^2}{|\Delta(z)|^2(1-|r(z)|^2)^2}.
$$
因为 $0<|r(z)|<1$（$r+r^{-1}=z$ 排除 $r=0$）且 $\Delta(z)\ne0$，此式严格正实。这也直接等于独立实 OU 模式的各系数绝对值平方乘方差后求和，不可把 $|r|^2$ 误换为 $r^2$，后者对应的是复双线性矩而可能不是正实数。

</div>

<div data-mb-solution="ch178-ex03-answer" data-mb-for="ch178-ex03">

在无穷虚轴，$r(z)\sim1/z$、$\Delta(z)\sim z$，类似地对 $w$ 成立，故 $q=e^{-t/2}r(z)r(w)\sim e^{-t/2}/(zw)$ 且趋零。由 (178.4)，$z^2w^2E[R(0,z)R(t,w)]\to(2/\beta)e^{-t/2}$。从 (178.3) 看，$z^2r(z)/\Delta(z)\to1$，而高阶模式系数更快衰减；因此首项为 $U_1$ 的协方差。有限矩阵的大虚参数展开也以 $n/z$ 的确定性项开始，中心化后首项为 $z^{-2}$ 乘迹波动。

</div>

<div data-mb-solution="ch178-ex04-answer" data-mb-for="ch178-ex04">

令 $q=e^{-t/2}r(z)r(w)$，固定 $z,w$ 时 $q$ 随 $t\to\infty$ 趋零。用 $q/(1-q)^2=q+O(q^2)$，得
$$
E[R(0,z)R(t,w)]=\frac{2r(z)r(w)}{\beta\Delta(z)\Delta(w)}e^{-t/2}+O_{z,w,\beta}(e^{-t}).
$$
这里首系数正是第一模式的两系数乘积乘其平衡方差 $2/\beta$。其余模式速率至少为 1，因此进入指数 $e^{-t}$ 及更小项。

</div>

<div data-mb-solution="ch178-ex05-answer" data-mb-for="ch178-ex05">

记 $a=\sup_K|r|<1$、$b=\sup_K|\Delta^{-1}|<\infty$。则尾级数的均值最大模不超过
$$
E\sup_{t\le T,z\in K}\left|\sum_{k>m}\frac{r(z)^k}{\Delta(z)}U_k(t)\right|
\le b\sqrt C\sum_{k>m}k a^k
=b\sqrt C,a^{m+1}\left(\frac{m+1}{1-a}+\frac a{(1-a)^2}\right).
$$
第一步由三角不等式和 Cauchy–Schwarz，第二步由几何级数的微分或移指标得到。因 $a<1$ 固定，这是几何衰减乘至多线性因子。其常数会依赖紧集，不能同时把该紧集扩至贴近整个实谱而保留相同几何比。

</div>

## 第一百七十九章

[返回本章习题](179_dyson_dynamic_log_determinant_log_correlated_field.md#习题)

<div data-mb-solution="ch179-ex01-answer" data-mb-for="ch179-ex01">

因为 $U_k$ 实值，从 (179.2) 取实部即得系数 $-\operatorname{Re}(r^k)/k$。独立模式平衡方差为 $2k/\beta$，所以
$$
\operatorname{Var}V=\frac2\beta\sum_{k\ge1}\frac{(\operatorname{Re}r^k)^2}{k}
=\frac1\beta\sum_{k\ge1}\frac{|r|^{2k}+\operatorname{Re}(r^{2k})}{k}
=-\frac1\beta[\log(1-|r|^2)+\log|1-r^2|].
$$
最后一步用 $|r|<1$ 及对数幂级数。这恰为 (179.5)，也直接说明其非负性来自一系列实方差之和。

</div>

<div data-mb-solution="ch179-ex02-answer" data-mb-for="ch179-ex02">

由习题 178.1，$r(iy)=-ia$，其中 $a=2/(y+\sqrt{y^2+4})\in(0,1)$。故 $|1-r^2|=1+a^2$、$1-|r|^2=1-a^2$，所以 $\operatorname{Var}V=-(1/\beta)\log(1-a^4)$。根方程给 $a^{-1}-a=y$，即 $1-a^2=ya$，当 $y\downarrow0$ 有 $a\to1$，于是 $(1-a^4)/y=a(1+a^2)\to2$。取对数得到 $\operatorname{Var}V=(1/\beta)\log(1/y)-(1/\beta)\log2+o(1)$，和 (179.6) 的内部发散常数相同。

</div>

<div data-mb-solution="ch179-ex03-answer" data-mb-for="ch179-ex03">

同一内点处 $r(E+i\eta)\to e^{-i\theta}$，时间差为正使 $\rho=e^{-t/2}\in(0,1)$。代入 (179.4) 两项中，第一项 $\rho r(z)r(w)\to\rho e^{-2i\theta}$，第二项 $\rho r(z)\overline{r(w)}\to\rho$，得有限值
$$
-\frac1\beta\big[\log|1-\rho e^{-2i\theta}|+\log(1-\rho)\big].
$$
因 $\rho<1$，两个对数参数均严格远离零。时间差消除了同地点的对角奇点；若再让 $t\downarrow0$，则第二项按对数发散，属于另一层极限。

</div>

<div data-mb-solution="ch179-ex04-answer" data-mb-for="ch179-ex04">

$E=-1,F=1$ 都在谱内且不同，(179.7) 直接给 $-(1/\beta)\log 2<0$。协方差矩阵半正定并不要求每个非对角元素非负，只要求任意线性组合的方差非负（双坐标时交叉项绝对值至多方差几何均值）。有限虚部处，(177.2) 给中心实过程的 Gram 型协方差，原本就半正定；在本题边界对角方差还依 (179.6) 发散，所以有限的负交叉协方差不与任何这些约束矛盾。

</div>

<div data-mb-solution="ch179-ex05-answer" data-mb-for="ch179-ex05">

写 $q=\rho r(z)r(w)$，对 $-(2/\beta)\log(1-q)$ 先求 $z$ 导数得到 $(2/\beta)\rho r'(z)r(w)/(1-q)$，再求 $w$ 导数得
$$
\frac2\beta\frac{\rho r'(z)r'(w)}{(1-q)^2}
=\frac2\beta\frac{q}{\Delta(z)\Delta(w)(1-q)^2},
$$
其中使用 (178.1) 的两个负号抵消。正是 (178.4)。在非实复参数紧区域，$|r(z)|,|r(w)|$ 都有固定严格小于一的上界，对数级数及所需的导数级数均一致绝对收敛，因此这些解析运算合法。靠近实轴的谱支撑时该统一保证消失，不能从此微分公式直接断言实轴或任意随维数变化虚部上的 resolvent 极限。

</div>

## 第一百八十章

[返回本章习题](180_regular_tree_kesten_mckay_adjacency_resolvent.md#习题)

<div data-mb-solution="ch180-ex01-answer" data-mb-for="ch180-ex01">

长度 2 的距离变化只能为 $0\to1\to0$：第一步有 $d$ 种，第二步唯一，所以二阶矩 $m_2=d$。长度 4 的距离 Dyck 路径有 $UDUD$、$UUDD$ 两种，其中 $U$ 表示远离根，$D$ 表示向根。前者两个从根出发的步各有 $d$ 种，贡献 $d^2$；后者从根出发有 $d$ 种、再远离一步有 $d-1$ 种，贡献 $d(d-1)$。总得 $m_4=d(2d-1)$。方差 $d$ 的半圆律具有二阶矩 $d$、四阶矩 $2d^2$，所以虽然二阶矩相同，四阶矩相差 $d$，固定度下不是半圆律。

</div>

<div data-mb-solution="ch180-ex02-answer" data-mb-for="ch180-ex02">

$d=2$ 时 $q=1$，由 (180.3)，$g=(z-\sqrt{z^2-4})/2$，故 $G_2=1/(z-2g)=1/\sqrt{z^2-4}$。在 $|x|<2$，平方根上侧极限为 $i\sqrt{4-x^2}$，所以密度为 $1/(\pi\sqrt{4-x^2})$。端点 $x=\pm2$ 处 $|G_2(x+i\eta)|$ 为 $O(\eta^{-1/2})$。概率测度在固定 $x$ 的原子质量为 $\lim_{\eta\downarrow0}[-\eta\operatorname{Im}G_2(x+i\eta)]$，由 Poisson 积分核的支配收敛得到，因此这里为零。平方根奇异性只给可积密度发散而非原子。

</div>

<div data-mb-solution="ch180-ex03-answer" data-mb-for="ch180-ex03">

$d=3$ 给支撑 $[-2\sqrt2,2\sqrt2]$，密度
$$
\rho_3(x)=\frac{3\sqrt{8-x^2}}{2\pi(9-x^2)}\mathbf1_{\{|x|<2\sqrt2\}}.
$$
任何有限三正则图的每行邻接矩阵和都是 3，所以全一向量是特征值 3 的特征向量，且 $3>2\sqrt2$。连通时该平凡特征值为简单根，但仅这个根的经验权重 $1/n$ 趋零。这解释了有限图可以有支撑外特征值而仍满足弱谱极限，不能把宏观密度支撑理解为有限图所有特征值的硬边界。

</div>

<div data-mb-solution="ch180-ex04-answer" data-mb-for="ch180-ex04">

长度 6 的非负 Dyck 路径共有五种：$UUUDDD,UUDUDD,UUDDUD,UDUUDD,UDUDUD$。每个向根的步唯一，每个从根出发的 $U$ 有 $d$ 种，其他向外的 $U$ 有 $d-1$ 种。前两条只有一次从根出发，共 $2d(d-1)^2$；中间两条各两次从根出发，共 $2d^2(d-1)$；最后一条三次从根出发，贡献 $d^3$。所以 $m_6=2d(d-1)^2+2d^2(d-1)+d^3=d(5d^2-6d+2)$。对 $d=2$ 得 20，等于无限整数线长度 6 的返回步行数 $\binom63$。

</div>

<div data-mb-solution="ch180-ex05-answer" data-mb-for="ch180-ex05">

无限二正则树是双向整数线。固定半径 $R$，当 $L_n>2R+1$ 时每个环图的任意顶点半径 $R$ 诱导邻域都是长 $2R$ 边的路径，恰与整数线根邻域同构。因此坏顶点比例最终为零，定理 180.3 立即给经验谱弱收敛到密度 $\mathbf1_{|x|<2}/(\pi\sqrt{4-x^2})$ 的反正弦律。这个论证对每个环图的顶点数不必相同，也不需计算特征值的三角公式，因为固定闭路矩已经由局部邻域决定。

</div>

## 第一百八十一章

[返回本章习题](181_random_regular_configuration_simplicity_spectral_limit.md#习题)

<div data-mb-solution="ch181-ex01-answer" data-mb-for="ch181-ex01">

$d=3$ 时 $N_L=n\binom32=3n$；$N_D=2\binom n2\binom32^2=9n(n-1)$。由 (181.1)，$E L_n=3n/(3n-1)\to1$，$ED_n=9n(n-1)/[(3n-1)(3n-3)]\to1$（$n$ 按偶数可行维数增长）。定理 181.2 给简单性概率极限 $e^{-(1+1)}=e^{-2}$。这里两个期望之和不直接等于“不简单”的概率，后者来自全部下降阶乘矩及容斥的零计数极限。

</div>

<div data-mb-solution="ch181-ex02-answer" data-mb-for="ch181-ex02">

三条平行边中任取两条，恰形成一个指定双边见证，共 $\binom32=3$ 个。若两见证不同且共享一条边，它们的并图为两顶点之间三条边，故 $v=2,e=3$，连通分量圈秩 $e-v+1=2$。因此两互异见证即使共享一条实际边，也仍满足并图 $e\ge v+1$ 的稀有贡献条件；但并不相互排斥，因为在一组三重边中它们完全可以同时出现。

</div>

<div data-mb-solution="ch181-ex03-answer" data-mb-for="ch181-ex03">

令 $\epsilon_{n,R}$ 为坏顶点比例。引理 181.1 对每个顶点给概率上界 $C_{d,R}/n$，故 $E\epsilon_{n,R}\le C_{d,R}/n$。Markov 不等式给 $\Pr(\epsilon_{n,R}>n^{-1/2})\le n^{1/2}E\epsilon_{n,R}\le C_{d,R}n^{-1/2}$。条件在简单性上时同一事件的条件概率不超过该上界除以 $\Pr(X_n=0)$。由于定理 181.2 证明此分母收敛至严格正数，故大 $n$ 时其倒数有常数上界，渐近阶仍为 $O_{d,R}(n^{-1/2})$。这里不要求不同顶点的坏事件独立。

</div>

<div data-mb-solution="ch181-ex04-answer" data-mb-for="ch181-ex04">

根据 (181.2)，$d=2$ 的简单性概率极限为 $e^{-3/4}$，$d=4$ 的为 $e^{-15/4}$，后者更小，二者比值（4 正则除以 2 正则）为 $e^{-3}$。固定度论证中的阶乘矩渐近误差常数依赖 $d$，而简单性极限本身随 $d$ 增大快速趋零；条件化所使用的分母正下界也不能统一于无界 $d$。因此这两个确定度数的计算不能证明任意 $d_n$ 增长时仍有同一近似，必须另证随 $d_n$ 的统一配对计数和误差界。

</div>

<div data-mb-solution="ch181-ex05-answer" data-mb-for="ch181-ex05">

缩放是 $y=x/\sqrt{d-1}$，故新二阶矩为 $d/(d-1)$，四阶矩为 $d(2d-1)/(d-1)^2$。令 $d\to\infty$，分别趋于 1 和 2（标准半圆律的 $C_1$、$C_2$）。该计算与 (181.3) 的密度极限一致，但只用两个矩本身并不足以唯一确定分布；本章通过共同支撑内的显式密度与支配收敛完成了完整弱极限证明。

</div>

## 第一百八十二章

[返回本章习题](182_sparse_erdos_renyi_poisson_tree_spectral_moments.md#习题)

<div data-mb-solution="ch182-ex01-answer" data-mb-for="ch182-ex01">

记图的边数为 $E_n\sim\operatorname{Bin}(\binom n2,c/n)$。由于每条普通边在平方迹中按两个方向各计一次，$n^{-1}\operatorname{Tr}A_n^2=2E_n/n$，故
$$
E[n^{-1}\operatorname{Tr}A_n^2]=c(n-1)/n,\qquad
\operatorname{Var}(n^{-1}\operatorname{Tr}A_n^2)=\frac{2c(n-1)}{n^2}(1-c/n).
$$
期望趋于 $c$，方差趋于零且为 $O(n^{-1})$，恰给定理 182.1 的二阶 $L^2$ 收敛。这里使用独立具体边而不需要枚举其他词。

</div>

<div data-mb-solution="ch182-ex02-answer" data-mb-for="ch182-ex02">

五条距离路径为 $UUUDDD,UUDUDD,UUDDUD,UDUUDD,UDUDUD$。第一条沿三个逐代新子点后返回，期望 $c^3$。第二条根先选一个子点，在该子点连续做两次往返，允许两次选同一个孙点，故期望 $c E D^2=c^3+c^2$。第三条先两步远离再回根、再做一次根往返：给定根度 $D$，根的 $D$ 个子点的子点数之和的期望为 $Dc$，并有最后一次根选择数 $D$，得到 $c E D^2=c^3+c^2$。第四条按相反的次序也相同。最后一条是三次根往返，计数 $D^3$，期望 $c^3+3c^2+c$。相加得 $m_6(c)=5c^3+6c^2+c$。

</div>

<div data-mb-solution="ch182-ex03-answer" data-mb-for="ch182-ex03">

简单图的长度三闭路必须经过三个不同顶点并使用三条不同边，形成三角形。带起点和方向的排列数为 $(n)_3$，故
$$
\frac1n E\operatorname{Tr}A_n^3=\frac{(n)_3}{n}(c/n)^3=\frac{c^3(n-1)(n-2)}{n^3}\to0.
$$
每个三角形支撑为 $v=e=3$ 的有环图，归一化计数是 $n^{v-1-e}=n^{-1}$ 阶。树不可能具有奇数长度闭路，故不存在保留下来的三阶树词贡献。

</div>

<div data-mb-solution="ch182-ex04-answer" data-mb-for="ch182-ex04">

取 $M=\max(1,c)$，有 $m_{2k}\le (2k)^{2k}M^k$。因 $(2k)!\ge(2k/e)^{2k}$，当 $0<a<1/(e\sqrt M)$ 时，
$$
\int \cosh(ax)\mu_c(dx)=\sum_{k\ge0}\frac{a^{2k}m_{2k}}{(2k)!}\le\sum_{k\ge0}(e^2a^2M)^k<\infty .
$$
由 $e^{a|x|}\le2\cosh(ax)$，指数绝对矩存在。任何具有同样矩的概率测度也有这一界，故其指数变换在 $|\operatorname{Re}z|<a$ 的复带全纯，零点 Taylor 系数一致。解析唯一性给其在全带（包括虚轴）一致，再由 Fourier 变换唯一性得到原测度一致。因此无需假设固定度模型的紧支撑也可保证矩法的唯一性。

</div>

<div data-mb-solution="ch182-ex05-answer" data-mb-for="ch182-ex05">

缩放 $x/\sqrt c$ 后，二阶矩为 $c/c=1$；四阶矩 $(c+2c^2)/c^2=2+1/c$；六阶矩 $(c+6c^2+5c^3)/c^3=5+6/c+1/c^2$。随 $c\to\infty$ 分别趋于 $1,2,5$，恰为标准半圆律的 $C_1,C_2,C_3$。超出的低阶 $c$ 幂项对应某些边经过四次或更多次的闭路；在固定 $c$ 时不能忽略，而在归一的大平均度极限中被衰减。完整的弱收敛还使用所有阶矩及唯一性，而非仅比较三个矩。

</div>

## 第一百八十三章

[返回本章习题](183_poisson_tree_extinction_component_spectral_atoms.md#习题)

<div data-mb-solution="ch183-ex01-answer" data-mb-for="ch183-ex01">

由 (183.2)，$\Pr(K=1)=e^{-c}$，$\Pr(K=2)=ce^{-2c}$，$\Pr(K=3)=\frac32 c^2e^{-3c}$。因此 $c\downarrow0$ 时三个概率分别为 $1-c+O(c^2)$、$c+O(c^2)$、$\frac32c^2+O(c^3)$，主阶与生成所需的零条、一条、两条边一致。注意总点数为 3 的树有不同的有根形状（根在中间或末端），故不能只把某个有根形状的概率当作总大小概率。

</div>

<div data-mb-solution="ch183-ex02-answer" data-mb-for="ch183-ex02">

三顶点路径的无根自同构群由恒等和两端交换组成，大小 2，因此 (183.4) 权重 $w_T=(3/2)c^2e^{-3c}$。三阶路径邻接矩阵的特征多项式是 $\lambda(\lambda^2-2)$，所以经验谱三个原子 $0,\pm\sqrt2$ 均重 $1/3$。其在有限树谱混合中对每个原子的贡献为 $w_T/3=\frac12 c^2e^{-3c}$。该权重已经通过公式合并了根在中心和根在两端的两种有根法则。

</div>

<div data-mb-solution="ch183-ex03-answer" data-mb-for="ch183-ex03">

单点树产生权重 $e^{-c}$ 全部在零；三点路径由上一题对零点贡献 $\frac12c^2e^{-3c}$。由于 (183.4) 的权重全非负且在 $c\le1$ 是完整概率测度，所以
$$
\mu_c(\{0\})\ge e^{-c}+\tfrac12c^2e^{-3c}.
$$
例如四点星图的邻接矩阵具有两维零特征空间，也会额外增加零点原子。故只保留这些大小的树仍仅得到下界，而非将所有产生零特征值的树形状均计入后的完整质量。

</div>

<div data-mb-solution="ch183-ex04-answer" data-mb-for="ch183-ex04">

由根的子点数条件概率 $\Pr(D=j\mid K<\infty)=e^{-c}c^j q_c^j/(j!q_c)$，再利用 $q_c=e^{c(q_c-1)}$，其条件律正是 Poisson$(cq_c)$，均值 $cq_c$。超临界中最小根处严格凸的 $F(x)=e^{c(x-1)}-x$ 的导数为负，所以 $cq_c-1<0$。而利用 Borel 概率有
$$
q_c\Pr_{cq_c}(K=k)=q_c\frac{e^{-cq_c k}(cq_c k)^{k-1}}{k!}
=\frac{q_c^k e^{-cq_c k}(ck)^{k-1}}{k!}
=\frac{e^{-ck}(ck)^{k-1}}{k!},
$$
最后使用 $q_c e^{-cq_c}=e^{-c}$，即为参数 $c$ 的有限大小概率。

</div>

<div data-mb-solution="ch183-ex05-answer" data-mb-for="ch183-ex05">

星图的中心是唯一度数为 3 的顶点，必须被自同构固定，三个叶子可任意置换，所以自同构群大小 $3!=6$。邻接算子在中心向量和三个叶子均匀归一向量张成的子空间上是 $\bigl(\begin{smallmatrix}0&\sqrt3\\\sqrt3&0\end{smallmatrix}\bigr)$，正交的叶子差方向二维为零。因此经验谱为 $\frac14\delta_{\sqrt3}+\frac14\delta_{-\sqrt3}+\frac12\delta_0$。在 (183.4) 中权重 $(4/6)c^3e^{-4c}=(2/3)c^3e^{-4c}$，零点贡献为 $c^3e^{-4c}/3$。该贡献对所有 $c>0$ 都存在（超临界时仍在有限树子测度内）。

</div>

## 第一百八十四章

[返回本章习题](184_poisson_tree_almost_sure_spectral_measure_cavity_law.md#习题)

<div data-mb-solution="ch184-ex01-answer" data-mb-for="ch184-ex01">

有限截断的闭路集合包含于原树的闭路集合，故 $\int x^{2k}\nu_R(dx)\le W_{2k}\le(Ck)^{2k}$，对所有 $R$ 成立。特别取 $k=1$ 得统一二阶矩上界。若需要传递固定的 $j$ 阶矩，选 $2k>j$，则
$$
\int_{|x|>L}|x|^j\nu_R(dx)\le L^{j-2k}(Ck)^{2k},
$$
令 $L\to\infty$ 时上界一致趋零。于是对任意弱收敛子序列，先乘一个有界连续截断函数通过弱收敛，再利用此尾界和极限的高阶矩界（Fatou 或截断积分）去掉截断，得到 $j$ 阶矩收敛。仅用二阶矩作紧性而不检查更高矩，不能自动传递全部阶数。

</div>

<div data-mb-solution="ch184-ex02-answer" data-mb-for="ch184-ex02">

深度一的树是具有 $D$ 个叶子的星形，叶子截断的根 resolvent 都是 $1/z$。由 (184.2) 的有限深度 Schur 公式，$G_1(z)=1/(z-D/z)=z/(z^2-D)$。对固定有限 $D$，当 $|z|>\sqrt D$，有几何级数
$$
G_1(z)=z^{-1}+Dz^{-3}+D^2z^{-5}+O_D(|z|^{-7}).
$$
从概率谱测度角度，二阶闭路数 $D$ 对应一次离根返回，四阶闭路数 $D^2$ 对应连续两次从根往返。由于没有孙点，不能出现进一步深入的闭路。

</div>

<div data-mb-solution="ch184-ex03-answer" data-mb-for="ch184-ex03">

取 $z=iy$。由 (184.2) 的有限深度递推，深度 $R$ 变换律为 $\mathcal F_z^R(\delta_{1/z})$，而无限树的变换律 $\mathsf P_*$ 是 $\mathcal F_z$ 的不动点。二者初始 $W_1$ 距离至多 $2/y$（全部值模至多 $1/y$），而每步压缩系数 $c/y^2<1$，所以
$$
W_1(\mathcal F_z^R(\delta_{1/z}),\mathsf P_*)\le (2/y)(c/y^2)^R.
$$
这个界要求高虚部，正是单坐标分布映射的严格收缩条件，不能由该式对 $y\le\sqrt c$ 的区域断言几何收敛。

</div>

<div data-mb-solution="ch184-ex04-answer" data-mb-for="ch184-ex04">

在根度 $D=0$ 事件上，腔方程中的和为空，故 $G_{\mathcal T}(z)=1/z$，概率 $\Pr(D=0)=e^{-c}$。事实上若 $D>0$，所有 $G_i(z)$ 虚部严格负，和不可能为零，于是根变换不能等于 $1/z$。树根度零时整树仅单点，其根谱测度为 $\delta_0$，所以它给平均谱测度的零原子贡献 $e^{-c}$，正是 (183.5) 中孤立顶点下界。其他树也可能有根处非零零特征投影，故完整零原子质量不必等于这一定义的变换事件概率。

</div>

<div data-mb-solution="ch184-ex05-answer" data-mb-for="ch184-ex05">

令 $\eta=\min(\operatorname{Im}z,\operatorname{Im}w)>\sqrt c$。取两个二维复输入律的任意耦合，抽取独立输入对 $(U_i,V_i)$，其中每个 $U_i,V_i$ 均含两个合法半平面值，并共用一个独立 $D\sim\operatorname{Poisson}(c)$。对两个输出向量的每个坐标，通分给该坐标差的模至多相应的输入差和除以 $\eta^2$，所以最大范数差至多 $\eta^{-2}\sum_{i\le D}\|U_i-V_i\|_\infty$。取期望再取耦合下确界得到收缩比例 $c/\eta^2<1$。二维状态所在的闭有界乘积空间紧，从而其概率律上的 $W_1$ 完备，Banach 定理给相应高虚部联合分布的唯一性。这里同一个 $D$ 和输入向量耦合保留了两个参数间的相关性。

</div>

## 第一百八十五章

[返回本章习题](185_poisson_tree_high_degree_resolvent_fluctuations_bias.md#习题)

<div data-mb-solution="ch185-ex01-answer" data-mb-for="ch185-ex01">

令 $m=EH_c$。给定 $D_c$, 中心子树项 $\sum_{i=1}^{D_c}(H_{c,i}-m)$ 的复双线性平方期望为 $D_c(EH_c^2-m^2)$，交叉项为零，且与条件均值修正 $m(D_c-c)$ 的双线性交叉期望也为零。除以 $c^2$ 再对 Poisson 变量取期望，利用 $ED_c=\operatorname{Var}D_c=c$，得
$$
E(S_c-m)^2=c^{-1}(EH_c^2-m^2)+c^{-1}m^2=c^{-1}EH_c^2 .
$$
它没有取复共轭，故必须是 $EH_c^2$。若改用绝对值平方，才对应 $c^{-1}E|H_c|^2$，而不是单独的 $|m|^2$。

</div>

<div data-mb-solution="ch185-ex02-answer" data-mb-for="ch185-ex02">

由习题 178.1，$g(iy)=-ia$，其中 $a=2/(y+\sqrt{y^2+4})>0$。定理 185.2 的极限为 $i a^3 Z$，所以其复模平方期望为 $a^6$，非共轭平方期望为 $-a^6$。这个复变量的实部恒为零，虚部是实 Gaussian 的比例缩放，因而不是旋转不变的各向同性复 Gaussian（非退化的各向同性复 Gaussian 的非共轭二阶矩为零）。沿虚轴的根谱变换本来就为纯虚数，因树的谱测度对反射 $x\mapsto-x$ 对称。

</div>

<div data-mb-solution="ch185-ex03-answer" data-mb-for="ch185-ex03">

由证明定理 185.4 时的恒等式 $m_c-h_c=(1-h_cg)(m_c-g)$，以及 $|h_cg|\le\eta^{-2}<1$，得
$$
|m_c-g|\le\frac{|m_c-h_c|}{1-|h_cg|}
\le\frac1{c\eta^5(1-\eta^{-2})}.
$$
这在任意固定 $\eta>1$ 时给显式 $O(c^{-1})$ 上界。若 $\eta\le1$，这个简单的统一分母界不能用，但 $h_c\to g$ 且 $|g(z)|<1$ 仍能在固定参数下保证实际分母不消失，故定理 185.4 的点态偏差依然成立。

</div>

<div data-mb-solution="ch185-ex04-answer" data-mb-for="ch185-ex04">

两参数的联合极限为 $(g(z)^3 Z,g(w)^3 Z)$，共享同一个根子点数的标准化实高斯极限 $Z$。双线性二阶矩为 $g(z)^3g(w)^3$，共轭二阶矩为 $g(z)^3\overline{g(w)^3}$，均来自 $E Z^2=1$。要传递有限 $c$ 的协方差，除了联合弱收敛，还需两中心变量乘积的一致可积性。这里可以验证：由 $H-h_c=h_cH\delta$ 及引理 185.3，$E|\sqrt c(H-h_c)|^4\le c^2\eta^{-8} E|\delta|^4=O_z(1)$，而 $\sqrt c|m_c-h_c|=O(c^{-1/2})$；故每个实际中心变量的四阶矩一致有界。Cauchy–Schwarz 于是给两参数乘积平方的一致界，足以把二阶矩传递给极限，而不仅是形式上写出极限 Gaussian 的矩。

</div>

<div data-mb-solution="ch185-ex05-answer" data-mb-for="ch185-ex05">

标准半圆 Stieltjes 变换的大参数展开为 $g=z^{-1}+z^{-3}+2z^{-5}+5z^{-7}+\cdots$。因此 $g^5=z^{-5}+5z^{-7}+O(z^{-9})$，$(1-g^2)^{-1}=1+z^{-2}+O(z^{-4})$，相乘得
$$
\frac{g^5}{1-g^2}=z^{-5}+6z^{-7}+O(z^{-9}).
$$
第 182 章的归一二阶矩为 $1$、四阶矩为 $2+1/c$、六阶矩为 $5+6/c+1/c^2$，各自相对半圆矩的一阶偏差乘 $c$ 后为 $0,1,6$。正与上述函数在 $z^{-3},z^{-5},z^{-7}$ 的系数吻合。这是两个独立计算的一致性核对，不是仅用点态 Stieltjes 收敛直接传递不受控制的高阶矩差商。

</div>

## 第一百八十六章

[返回本章习题](186_sparse_erdos_renyi_max_degree_spectral_norm_orientation.md#习题)

<div data-mb-solution="ch186-ex01-answer" data-mb-for="ch186-ex01">

由定理 186.1 证明中的组合尾界，$\Pr(D_{\max}\ge k)\le n(ec/k)^k$。对 $k=\lceil2\log n/\log\log n\rceil$，有 $k\log k=(2+o(1))\log n$ 且 $k\log(ec)=o(\log n)$，所以对数上界为 $\log n+k\log(ec)-k\log k=(-1+o(1))\log n$。故事件概率至多 $n^{-1+o(1)}$。这只用并集界，不要求顶点度之间独立。

</div>

<div data-mb-solution="ch186-ex02-answer" data-mb-for="ch186-ex02">

将顶点分为不交的 $U,V$，每个 $u\in U$ 的跨组边数使用的随机边集合为 $\{\{u,v\}:v\in V\}$。对两个不同的 $u$，这两个集合完全不交，因 Erdős–Rényi 模型不同无向边独立，所以这些边数独立且都服从 $\operatorname{Bin}(|V|,c/n)$。但若计全度数，两个顶点 $u,u'$ 的度都包含同一条随机边 $\{u,u'\}$，因而共有一个非退化 Bernoulli 项，不是独立。跨组边数虽只计了部分度，却已足以建立相同的首阶最大度下界。

</div>

<div data-mb-solution="ch186-ex03-answer" data-mb-for="ch186-ex03">

$c=1,k=3$ 时 $a=e(e/6)^3=e^4/216\approx0.253<1$。因而由引理 186.2，每个非空诱导子图以趋于一概率有度数至多 $2k-1=5$ 的顶点。依次删除这种顶点并把边从先删向后删定向，即得出度上界 5。这个上界来自足够方便的稠密子图并集估计，只保证存在一个固定度数的上界，并未优化选取 $k$ 或精确计算该模型的退化度。

</div>

<div data-mb-solution="ch186-ex04-answer" data-mb-for="ch186-ex04">

把每条星图边从叶子指向中心，则所有叶子出度为 1，中心出度为零。邻接矩阵在中心向量及所有叶子等权单位向量的张成空间中为
$\begin{pmatrix}0&\sqrt\Delta\\\sqrt\Delta&0\end{pmatrix}$，在叶子差向量所张空间为零，因此谱范数精确为 $\sqrt\Delta$。命题 186.3 给它 $\sqrt\Delta\le\|A\|\le2\sqrt\Delta$。实际取下界说明利用 $\|B+B^T\|\le2\|B\|$ 得到的常数只作普适控制，未利用星图的块反对称结构来改善上界。

</div>

<div data-mb-solution="ch186-ex05-answer" data-mb-for="ch186-ex05">

由 Markov 矩估计，对任意 $R>0$，
$$
\mu_n(\{|x|>R\})\le R^{-2}n^{-1}\operatorname{Tr}A_n^2 .
$$
第 182.1 题给右侧期望 $R^{-2}c(n-1)/n\le c/R^2$。所以令 $R$ 大时，经验谱落在该区间外的相对质量在期望意义下很小；但定理 (186.4) 同时表明任意固定 $R$ 内最终都不可能包含全部谱。这不矛盾，因为谱范数只由一个极端点决定，经验谱质量以 $1/n$ 为单点权重。

</div>

## 第一百八十七章

[返回本章习题](187_sparse_erdos_renyi_local_weak_degree_pruning_spectral_approximation.md#习题)

<div data-mb-solution="ch187-ex01-answer" data-mb-for="ch187-ex01">

取有根半径一图函数 $f$ 为“根无邻点”的示性函数，它有界，Poisson 树根度服从 Poisson$(c)$，故极限函数期望为 $e^{-c}$。由 (187.1)，孤立顶点比例依 $L^2$ 收敛至该值。每个孤立顶点对应一个邻接矩阵零特征向量，因此经验零特征值质量至少为孤立比例。极限谱在零点的下界 $e^{-c}$ 则由第 183 章的单点有限树贡献确认；由于零是一个原子，不能直接只用弱收敛就主张该点的质量精确收敛。

</div>

<div data-mb-solution="ch187-ex02-answer" data-mb-for="ch187-ex02">

设坏顶点为 $v$，令 $e_v$ 是其坐标单位向量，$a=Ae_v$ 是其邻接列。由于简单图无自环，$e_v^Ta=0$。剪除后矩阵 $A'=A-e_va^T-ae_v^T$，两个减项分别消去坏点行和列，其他元不变。故 $\operatorname{rank}(A-A')\le\operatorname{rank}(e_va^T)+\operatorname{rank}(ae_v^T)\le2$。多个坏点可使用投影分解一次得到至多两倍坏点数，不需要知道坏点之间是否相邻。对单个坏点秩不等式正给最大分布函数差 $2/n$ 的上界。

</div>

<div data-mb-solution="ch187-ex03-answer" data-mb-for="ch187-ex03">

$D=1$ 时一条保留边的两端原始度均不超过 1，而它们已有这一条边，所以两端原始度恰为 1，原始分量只有这两个顶点。对 Poisson 根树，根子点数恰为 1 的概率是 $ce^{-c}$，且其唯一子点没有后代的概率为 $e^{-c}$，独立，故根在保留两点边中的概率 $p=ce^{-2c}$。在该事件上根谱为 $\frac12(\delta_{-1}+\delta_1)$，否则根经剪除后为孤立点，根谱为 $\delta_0$。因此
$$
\mu_{c,1}=(1-ce^{-2c})\delta_0+\tfrac12ce^{-2c}(\delta_{-1}+\delta_1)
$$
支撑正是 $\{-1,0,1\}$，确实包含于 $[-1,1]$。

</div>

<div data-mb-solution="ch187-ex04-answer" data-mb-for="ch187-ex04">

取 $D=10$、$c=2$，Poisson 尾估计给 $p_D\le2^{11}/11!$。故 (187.3) 的误差上界为 $2p_D\le4096/39916800\approx1.026\times10^{-4}$。这里剪除规则允许原图有任意高连接点，误差只由坏点比例（其极限为 Poisson 尾）控制，并没有假设最大度小于 10。事实上定理 186.1 表明固定 $c$ 时最大度趋于无穷，仍完全可以在谱质量意义下使用这个固定阈值的近似。

</div>

<div data-mb-solution="ch187-ex05-answer" data-mb-for="ch187-ex05">

设随机最大差为 $d_n$，上界依概率为 $b$ 意味对任意 $\epsilon>0$ 有 $\Pr(d_n>b+\epsilon)\to0$。取 $t$ 为两个极限分布函数的共同连续点，则两列随机分布函数在该点依概率收敛到确定值。若确定差大于 $b$，取足够小的 $\epsilon$，概率趋于一时两随机值的差必大于 $b+\epsilon$，与最大差上界矛盾。所以共同连续点处差不超过 $b$。对任意其他点 $t$，两函数各至多有可数个不连续点，可选共同连续点序列从右侧递减至 $t$。利用分布函数右连续性传递上界到 $t$，故对所有点取上确界仍不超过 $b$。这规避了在原子位置直接用弱收敛的错误推论。

</div>

## 第一百八十八章

[返回本章习题](188_erdos_renyi_diverging_variance_semicircle_triangular_array.md#习题)

<div data-mb-solution="ch188-ex01-answer" data-mb-for="ch188-ex01">

记 $p=p_n,q=1-p,v_n=npq$。中心 Bernoulli 在成功时为 $q$、失败时为 $-p$，故三阶矩为 $p q^3-q p^3=pq(q-p)$，四阶矩为 $p q^4+q p^4=pq(q^3+p^3)$。归一后得
$$
E H_{ij}^3=\frac{1-2p}{n\sqrt{v_n}},\qquad
E H_{ij}^4=\frac{1-3pq}{n v_n}.
$$
绝对三阶矩则为 $(p^2+q^2)/(n\sqrt{v_n})\le1/(n\sqrt{v_n})$；四阶矩因 $1-3pq\le1$，也不超过 $1/(n v_n)$。恰好验证 (188.2) 的两个对应上界。

</div>

<div data-mb-solution="ch188-ex02-answer" data-mb-for="ch188-ex02">

长度 4 的非零词只有一边经过四次，或者两边各经过两次且组成三顶点树。前者恰有一个规范词 $1,2,1,2,1$，贡献 $(n-1)E H_{12}^4$；后者有两个规范词（距离路径 $UUDD$、$UDUD$），每个贡献 $(n-1)(n-2)/n^2$，因为不同边方差均为 $1/n$。故
$$
E M_{4,n}=\frac{(n-1)(1-3p_n(1-p_n))}{n v_n}+\frac{2(n-1)(n-2)}{n^2}.
$$
第一项在 $v_n\to\infty$ 时趋零，第二项趋于 2，即半圆四阶矩。若 $v_n$ 不发散，一边经过四次的贡献未必消失，这正是稀疏固定度与半圆律的差别。

</div>

<div data-mb-solution="ch188-ex03-answer" data-mb-for="ch188-ex03">

两种参数都有 $v_n=n^{1-\alpha}(1-n^{-\alpha})\to\infty$，因此都适用定理 188.3。第一种平均度趋于无穷但边概率趋零，第二种边概率趋一而补图的平均度趋于无穷。由于互为补图，中心化归一矩阵的概率律互为整体相反数，而标准半圆律对原点对称，所以极限宏观谱一致。这里既不需固定正边概率下界，也不要求原图本身的非边数比例是固定常数。

</div>

<div data-mb-solution="ch188-ex04-answer" data-mb-for="ch188-ex04">

简单图中心矩阵仍有零对角，所以一个长度三闭路的非零矩阵乘积必须使用三个不同顶点，支撑为三角形，每个无向边恰经过一次。三个独立中心化条目的乘积期望为零，因此 $E M_{3,n}=0$ 精确成立，即使 $p_n\ne1/2$ 导致单个条目的三阶矩不为零。相比之下，未中心的邻接三角形因边指示变量均值 $p_n>0$，期望为 $p_n^3$；中心化使这个单边出现型图的贡献在任何有限维都消失。

</div>

<div data-mb-solution="ch188-ex05-answer" data-mb-for="ch188-ex05">

$k=2r$ 固定，含环的词贡献由 (188.3) 至多为 $O_k(n^{-1})$（充分大 $n$ 时 $v_n\ge1$）；树而重复经过某边多于两次的词有 $e\le r-1$，故 $k-2e\ge2$，贡献为 $O_k(v_n^{-1})$。其余为 $C_r$ 个 Catalan 词，每个贡献 $(n)_{r+1}/n^{r+1}=1+O_k(n^{-1})$。固定有限词求和即得 $E M_{2r,n}=C_r+O_k(n^{-1}+v_n^{-1})$。然而规范词数及各常数都可能随 $k$ 快速增长，因而不能只凭固定阶估计令 $k$ 随 $n$ 任意增长；那是证明极端特征值上界时需要另外处理的技术问题。

</div>

## 第一百八十九章

[返回本章习题](189_erdos_renyi_slow_degree_growth_spectral_edge_failure.md#习题)

<div data-mb-solution="ch189-ex01-answer" data-mb-for="ch189-ex01">

此时 $p_n=(\log\log n)/n\to0$，$v_n=(\log\log n)(1-p_n)\to\infty$，故定理 188.3 给中心归一邻接矩阵的经验谱依概率趋于标准半圆律。又 $c_n=\log\log n\to\infty$ 且 $c_n=o(\log n)$，所以定理 189.2 同时给 $\|H_n\|\xrightarrow{P}+\infty$。这表明即使在同一个模型内、同一归一尺度上，宏观谱律也不意味着极端谱受其支撑控制。

</div>

<div data-mb-solution="ch189-ex02-answer" data-mb-for="ch189-ex02">

在顶点 $0,1,2,3,4$ 上，颜色边集合为
$$
\begin{array}{c|c}
0&\{1,4\},\{2,3\}\\
1&\{0,1\},\{2,4\}\\
2&\{0,2\},\{3,4\}\\
3&\{0,3\},\{1,2\}\\
4&\{0,4\},\{1,3\}
\end{array}
$$
每类两边互不相交，剩下一个顶点不在该匹配中；十条普通无向边均恰出现一次。一般 $n$ 时同样由固定 $i$ 和颜色唯一确定其潜在伙伴证明匹配性质，不要求颜色类含同样数目的边，或不存在未匹配顶点。

</div>

<div data-mb-solution="ch189-ex03-answer" data-mb-for="ch189-ex03">

在适当重排后的基中，每个匹配块为 $\left(\begin{smallmatrix}0&H_{ij}\\ H_{ij}&0\end{smallmatrix}\right)$，其平方为 $H_{ij}^2 I_2$，期望为 $I_2/n$。所以 $E X_a^2$ 是一个对角矩阵，匹配顶点上为 $1/n$、未匹配顶点上为 0。其范数至多 $1/n$，所有 $n$ 类的标量预算相加至多 1。若逐边拆为 $\binom n2$ 个同样范数 $1/n$ 的方差矩阵，则标量预算是 $\binom n2/n=(n-1)/2$，大于实际总方差矩阵范数 $(n-1)/n$。匹配分组减少了标量预算而不破坏独立性与幅度控制。

</div>

<div data-mb-solution="ch189-ex04-answer" data-mb-for="ch189-ex04">

取 $u=3\log n$，(189.6) 给
$$
\|H_n\|\le\sqrt{6\log n}+\frac{2\log n}{\sqrt{v_n}}
$$
以至少 $1-2/n^2$ 的概率成立。若 $v_n\asymp\log n$，两项都为 $O(\sqrt{\log n})$，因此得到的范数上界为该量级。它远大于固定常数 2，不能证明极端特征值趋近半圆边缘。矩阵 Bernstein 界在这里提供可计算的整体浓缩控制，但若要得到最优边缘还需细致的高阶矩或其他专门方法。

</div>

<div data-mb-solution="ch189-ex05-answer" data-mb-for="ch189-ex05">

补图的边概率为 $(\log\log n)/n$，补图满足习题 189.1 中缓慢增长平均度的全部条件。归一方差尺度对原图与补图相同，中心化矩阵又互为相反数，所以原稠密图的经验谱也趋于标准半圆律（反射保持半圆律），范数则和补图的范数相同而趋无穷。原图的度数本来便约为 $n$，不能拿其直接与稀疏图的平均度比较来证明中心归一谱异常；真正造成异常的是中心化后缺边对应的稀疏补图度波动。

</div>

## 第一百九十章

[返回本章习题](190_nonbacktracking_matrix_ihara_bass_determinant.md#习题)

<div data-mb-solution="ch190-ex01-answer" data-mb-for="ch190-ex01">

按题设顺序，允许的转移只有 $(1,2)\to(2,3)$ 和 $(3,2)\to(2,1)$，故
$$
B=\begin{pmatrix}
0&0&1&0\\
0&0&0&0\\
0&0&0&0\\
0&1&0&0
\end{pmatrix}.
$$
两条非零转移所到达的边均无后继，因此 $B^2=0$，四个特征值都为零，$\det(I-uB)=1$。对顶点三阶多项式，$D=\operatorname{diag}(1,2,1)$，故行列式为 $(1+u^2)-2u^2=1-u^2$。因为 $m-n=-1$，(190.3) 同样得到 1。

</div>

<div data-mb-solution="ch190-ex02-answer" data-mb-for="ch190-ex02">

设孤立点在第三坐标，则 $A=\left(\begin{smallmatrix}0&1&0\\1&0&0\\0&0&0\end{smallmatrix}\right)$、$D=\operatorname{diag}(1,1,0)$。于是 Bass 多项式为
$$
\begin{pmatrix}1&-u&0\\-u&1&0\\0&0&1-u^2\end{pmatrix},
$$
行列式为 $(1-u^2)^2$。图有 $n=3,m=1$，右侧的额外幂 $(1-u^2)^{-2}$ 恰与之相消，延拓到全部复 $u$ 后恒等为 1。原图唯一的边两个方向均无允许后继，$B$ 是零矩阵，确实符合行列式公式。

</div>

<div data-mb-solution="ch190-ex03-answer" data-mb-for="ch190-ex03">

三角形的非回溯转移在顺向、逆向分别构成三循环，所以 $\det(I-uB)=(1-u^3)^2$。另一方面 $n=m=3,D=2I$，Bass 顶点多项式行列式为
$$
(1-2u+u^2)(1+u+u^2)^2
=[(1-u)(1+u+u^2)]^2=(1-u^3)^2.
$$
两个计算吻合且都包含 $u=1$ 的根重数。这同时说明有向边空间的两个环方向在行列式中各贡献一份，而不是把无向简单环仅计一次。

</div>

<div data-mb-solution="ch190-ex04-answer" data-mb-for="ch190-ex04">

一阶迹要求有向边直接成为自身后继，这需要它的头尾为同一点，简单图没有自环故不可能。二阶迹要求 $e=(i,j)$ 到 $f=(j,i)$ 再回 $e$，是禁止的反转。因此两迹均为零。三阶循环非回溯闭路必须沿三个不同顶点形成三角形，且任何三角形顺向及逆向都允许这种游走。每方向有三个起始有向边，故 $\operatorname{Tr}B^3=6C_3$，其中 $C_3$ 是无向三角形数。

</div>

<div data-mb-solution="ch190-ex05-answer" data-mb-for="ch190-ex05">

设叶子为 $v$、邻点为 $w$。有向边 $(w,v)$ 无允许后继，而 $(v,w)$ 无允许前驱：到达 $v$ 仅可能来自 $w$，随后返回 $w$ 被禁止。因此任何循环非回溯闭路均不可能经过这两个状态。删除叶子边并删该顶点后，所有剩余有向边之间的转移完全不变，故每个正整数阶的 $\operatorname{Tr}B^k$ 都不变。由 (190.6)，两图的 $-\log\det(I-uB)$ 在零点邻域相同，从而其行列式多项式恒等。删除状态可以减少零特征值的代数重数；因零特征值对 $\det(I-uB)$ 贡献常数 1，维数变化与该行列式不变不矛盾。

</div>

## 第一百九十一章

[返回本章习题](191_regular_graph_nonbacktracking_spectral_correspondence.md#习题)

<div data-mb-solution="ch191-ex01-answer" data-mb-for="ch191-ex01">

$K_4$ 的邻接矩阵是 $J-I$，邻接特征值为 $3$（一次）、$-1$（三次）。取 $d=3,q=2,m=6,n=4$，由 (191.1)，$3$ 对应根 $2,1$，每个 $-1$ 对应 $(-1+i\sqrt7)/2$ 和 $(-1-i\sqrt7)/2$。额外因子给 $1,-1$ 各两次。故全部特征值是 $2$ 一次、$1$ 三次、$-1$ 两次、两个共轭非实根各三次。总数 $1+3+2+3+3=12=2m$，总和 $2+3-2-3=0$，符合简单图非回溯矩阵的零迹。

</div>

<div data-mb-solution="ch191-ex02-answer" data-mb-for="ch191-ex02">

$q=2$，因此 $\lambda=0$ 时二次方程 $z^2+2=0$ 给 $\pm i\sqrt2$，$\lambda=2\sqrt2$ 时为 $(z-\sqrt2)^2$，两根重合于圆周实轴交点。在 $\lambda=3$ 时为 $(z-2)(z-1)$，两根是 $2,1$。后者来自正则图的顶点常值向量；其中 $2=q$ 是非回溯矩阵的平凡最大模特征值（边常值向量），而 $1$ 与额外因子的根重合，其代数重数仍需相加。

</div>

<div data-mb-solution="ch191-ex03-answer" data-mb-for="ch191-ex03">

由 $T_2(x)=2x^2-1$，得 $2q T_2(A/(2\sqrt q))=A^2-2qI_n$。因此 (191.3) 给
$$
\operatorname{Tr}B^2=2(m-n)+nd-2qn
=nd-2n+nd-2(d-1)n=0,
$$
其中使用 $2m=nd$。若只计二次根而忘掉额外的 $1,-1$，一般会漏掉 $2(m-n)$，不能与禁止立即反转的直接计数相符。$d=2$ 时这一额外项才恰好为零。

</div>

<div data-mb-solution="ch191-ex04-answer" data-mb-for="ch191-ex04">

由 $s_3(\lambda)=\lambda^3-3q\lambda$ 及 $1+(-1)^3=0$，
$$
\operatorname{Tr}B^3=\operatorname{Tr}(A^3-3qA)=\operatorname{Tr}A^3
$$
因为简单图零对角给 $\operatorname{Tr}A=0$。直接计数时，所有长度三的普通闭路已经必须访问三个不同顶点：立即折返之后若还有一步回到出发点，就需自环。因此长度三闭路只能是带起点方向的三角形，普通邻接与循环非回溯迹恰好一致，而偶数阶通常不是如此。

</div>

<div data-mb-solution="ch191-ex05-answer" data-mb-for="ch191-ex05">

$d=4,q=3$。Kesten–McKay 律支撑在 $[-2\sqrt3,2\sqrt3]$ 上；由 (191.2)，全部映射根均在半径 $\sqrt3$ 的圆周上。式 (191.5) 给这两份映射的总质量 $2/d=1/2$，额外原子 $+1,-1$ 各占 $(d-2)/(2d)=1/4$，因此总质量为 1。宏观弱收敛仅控制归一经验测度；有限个甚至 $o(n)$ 个异常邻接特征值不会影响这个极限，它们对应的非回溯实根仍可能出现在圆周之外。排除非平凡异常值需要单独的谱边缘论证。

</div>

## 第一百九十二章

[返回本章习题](192_random_regular_short_cycles_joint_poisson.md#习题)

<div data-mb-solution="ch192-ex01-answer" data-mb-for="ch192-ex01">

$d=3$ 时 $q=2$，由 (192.2) 依次有 $\mu_1=1,\mu_2=1,\mu_3=8/6=4/3,\mu_4=16/8=2$。配置图简单当且仅当前两种见证均为零。由定理 192.3，它们联合趋于独立的 Poisson$(1)$，所以简单性概率极限是 $e^{-1}e^{-1}=e^{-2}$，与第 181 章公式一致。三、四环不影响图的简单性，它们在条件于简单性的极限中保留相同均值。

</div>

<div data-mb-solution="ch192-ex02-answer" data-mb-for="ch192-ex02">

先从 $n$ 顶点选两个无序顶点，共 $\binom n2$ 种；再分别从各自 $d$ 半边选两根无序半边，各 $\binom d2$ 种；这两对半边之间有两种一一对应的跨顶点配对方式。因此潜在双边见证数为
$$
2\binom n2\binom d2^2
=\frac{n(n-1)[d(d-1)]^2}{4}.
$$
正是 (192.1) 在 $\ell=2$ 的值。若实际出现三条平行边，会产生三种双边见证，因为每次取其中两条具体配对边，并非将整个多重边组仅计一次。

</div>

<div data-mb-solution="ch192-ex03-answer" data-mb-for="ch192-ex03">

共享一条实际边且其他顶点、边均彼此不同的两个三角形，共含 $v=4$ 点、$e=3+3-1=5$ 边，连通圈秩为 $e-v+1=2$。固定 $d$ 下，若相容，标号选择数至多 $O(n^4)$，五个强制配对共同出现概率为 $O(n^{-5})$，乘积是 $O(n^{-1})$。如果 $d$ 不足以提供模式所需半边，则相容选择不存在，贡献为零，仍符合上界。故该类型不会进入混合下降阶乘矩的非零主项。

</div>

<div data-mb-solution="ch192-ex04-answer" data-mb-for="ch192-ex04">

由推论 192.4，均匀简单 $3$ 正则图的三、四边形数联合趋于独立 Poisson 变量，均值分别 $4/3$ 和 $2$。所以同时没有三角形和四环的概率趋于 $e^{-4/3-2}=e^{-10/3}$。条件于存在三角形时，
$$
\frac{\Pr(C_{3,n}\ge1,C_{4,n}=0)}{\Pr(C_{3,n}\ge1)}
\longrightarrow
\frac{(1-e^{-4/3})e^{-2}}{1-e^{-4/3}}=e^{-2}.
$$
分母极限严格正，故条件化合法。这里是在固定 $d$ 和固定环长的极限下取得独立性，不是说有限随机图中的两个计数精确独立。

</div>

<div data-mb-solution="ch192-ex05-answer" data-mb-for="ch192-ex05">

推论 192.4 保证简单图混合矩收敛。对 $\ell\ne j$，$E C_{\ell,n} C_{j,n}\to\mu_\ell\mu_j$、分别的一阶矩趋于相应均值，故协方差趋零。对单个长度，用 $C^2=(C)_2+C$，即 $E C_{\ell,n}^2\to\mu_\ell^2+\mu_\ell$，因此方差趋于 $\mu_\ell$。不过只知道均值、方差及不同分量不相关并不能确定整个分布：例如均值和方差同为 1 的变量可在 0、2 上各取概率 $1/2$，却不是 Poisson$(1)$。联合极限还必须控制高阶混合矩并证明它们决定概率律，正如定理 192.3 的论证。

</div>

## 第一百九十三章

[返回本章习题](193_random_regular_nonbacktracking_trace_poisson_fluctuations.md#习题)

<div data-mb-solution="ch193-ex01-answer" data-mb-for="ch193-ex01">

在三环中每个有向边后继唯一，故 $B$ 分成两个 3 循环置换矩阵。对 $k=3,6,9$，每个块的 $k$ 次幂均为三阶单位矩阵，因此 $\operatorname{Tr}B^k=6$。只需选初始有向边（六种），后续绕行完全确定。若对每次绕行都再任选起点，便会把同一条长度 $k$ 的循环游走按多种人为分段重复计数，不符合 (190.1) 的矩阵乘法定义。

</div>

<div data-mb-solution="ch193-ex02-answer" data-mb-for="ch193-ex02">

两三角形共一点，设分别为 $(a,b,c)$ 与 $(a,d,e)$。支撑图有五点、六边，因此 $e-v=1$，其唯一度四点为 $a$。循环游走 $a,b,c,a,d,e,a$ 沿第一三角形后进入第二个，六条边各走一次，所有相邻边（包括末边 $e\to a$ 和首边 $a\to b$）均不相互反向。故这条闭路为长度六的非纯环模式，确实进入 $R_{6,n}$。在 $d\ge4$ 的配置模型下，其标号数和配对概率乘积至多为 $O(n^5)n^{-6}=O(n^{-1})$；$d<4$ 时该支撑不能出现。

</div>

<div data-mb-solution="ch193-ex03-answer" data-mb-for="ch193-ex03">

(193.3) 给 $W_3=6P_3$、$W_6=6P_3+12P_6$，其中 $P_3,P_6$ 独立、均值为 $q^3/6$ 和 $q^6/12$。于是 $E W_3=q^3$，$E W_6=q^3+q^6$。两者协方差为
$$
36\operatorname{Var}(P_3)=6q^3>0.
$$
所以 $W_3,W_6$ 不独立：它们共享三角形变量。此处第二个迹并不是只由六环计数决定，重复两次绕三角形也被计算。

</div>

<div data-mb-solution="ch193-ex04-answer" data-mb-for="ch193-ex04">

由 (193.5)，$Z_3=3q^{-3/2}(P_3-\mu_3)$、$Z_4=4q^{-2}(P_4-\mu_4)$。各自方差为 $9q^{-3}q^3/6=3/2$ 和 $16q^{-4}q^4/8=2$；协方差为零，且因为变量由两个独立 Poisson 变量分别生成，实际有联合独立性。对固定 $q\ge1$，方差均严格正而分布集中于可数离散点，并对其中许多点赋予正概率，故不可能是非退化连续 Gaussian 律。只看方差 $3/2,2$ 无法区分此处 Poisson 涨落和 Gaussian 涨落。

</div>

<div data-mb-solution="ch193-ex05-answer" data-mb-for="ch193-ex05">

六的约数中至少为三的只有 $3,6$，故
$$
Z_6=3q^{-3}(P_3-\mu_3)+6q^{-3}(P_6-\mu_6).
$$
独立性给方差为 $3q^{-3}/2+3$，而与 $Z_3$ 的协方差仅来自共享的 $P_3$，等于 $(3/2)q^{-3/2}$。令 $q\to\infty$，方差趋于 $3$，协方差趋于零；三环在 $Z_6$ 中的贡献依 $L^2$ 消失。$P_3,P_6$ 的均值分别随 $q$ 发散，标准化中心 Poisson 变量分别趋于标准正态，独立性使其极限联合独立，得到 $Z_3,Z_6$ 的极限分别为独立 $N(0,3/2)$ 和 $N(0,3)$。此计算先在固定度的图极限上进行，不是同步大度极限。

</div>
