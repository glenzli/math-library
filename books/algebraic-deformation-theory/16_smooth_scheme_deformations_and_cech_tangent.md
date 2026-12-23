# 第十六章　光滑概形如何通过交集发生形变

在一个光滑的仿射开集上，沿双数底扩大一次不会产生新的带标记形变。若一个光滑概形要用两个开集来覆盖，这个结论却不能分别用两次就得到整体刚性：两个开集各自选定的坐标，未必能在交集上对齐。先证明仿射上的平凡性，再看交集上哪些导子不能被两个局部坐标吸收。

## 16.1　一个光滑仿射开集没有新的局部模型

令 $k$ 为域，$X$ 为光滑、分离、有限型 $k$-概形。底环沿用第十二章的 $\mathsf{Art}_k$；$R$ 的极大理想记为 $\mathfrak m_R$。一个带标记 $R$-形变由平坦 $R$-概形 $X_R$ 和同构 $X_R\times_{\operatorname{Spec}R}\operatorname{Spec}k\simeq X$ 组成，同构必须保持该标记。因为 $\mathfrak m_R$ 幂零，特殊纤维嵌入不改变点和开集：任意仿射上每个素理想都包含定义纤维的幂零理想。故 $X$ 的开集 $U$ 对应 $X_R$ 的一个开集，记为 $U_R$。

**命题 16.1（仿射局部平凡，并能保留旧坐标）。** 若 $U\subset X$ 是仿射开集，记 $A=\Gamma(U,\mathcal O_X)$，则 $U_R$ 带标记同构于 $\operatorname{Spec}(A\otimes_k R)$。若给定满射 $R'\twoheadrightarrow R$，以及 $U_{R'}$ 还原到 $R$ 后的一个带标记平凡坐标，则可让 $U_{R'}$ 的平凡坐标抬升这一个。

**证明。** 此处使用两个背景结果：仿射概形的有限阶增厚仍仿射（[Stacks Project, Tag 06AD](https://stacks.math.columbia.edu/tag/06AD)）；光滑 $k$-概形的仿射开集的坐标环对幂零商有形式光滑提升性质（[Tags 02H6](https://stacks.math.columbia.edu/tag/02H6)、[0D0F](https://stacks.math.columbia.edu/tag/0D0F)）。这里需要的提升性质是：给定 $k$-代数满射 $C\to C/J$ 且 $J$ 幂零，任何 $k$-代数映射 $A\to C/J$ 能提升到 $C$；若先对平方零核陈述，可逐次沿 $J$ 的幂应用。

写 $U_R=\operatorname{Spec}B$，于是 $B$ 对 $R$ 平坦，且标记给出 $B/\mathfrak m_RB\simeq A$。提升恒等映射 $A\to B/\mathfrak m_RB$ 为 $k$-代数映射 $A\to B$，再延拓为 $R$-代数映射 $\Phi:A\otimes_k R\to B$。对每个非负整数 $q$，平坦性把理想幂的短正合列在与 $B$ 张量后保为正合，给出
$$
\mathfrak m_R^qB/\mathfrak m_R^{q+1}B
 \simeq (\mathfrak m_R^q/\mathfrak m_R^{q+1})\otimes_k A .
$$
定义 $\Phi$ 时在特殊纤维上取了恒等，故它在每个相邻商上也给出恒等。沿有限滤过从最高的非零层向下用短正合列，得到 $\Phi$ 本身是同构。

有给定的旧坐标时，换用 $B'$ 表示 $U_{R'}$ 的坐标环。旧坐标给出 $A\to B'/IB'$，其中 $I=\ker(R'\to R)$。形式光滑性抬升该映射，从而构成 $A\otimes_k R'\to B'$。上述滤过证明仍适用。$R'$-线性延拓的还原恰是给定的旧坐标，不只是另一个和它同构的坐标。$\square$

## 16.2　交集上的导子，模去局部换坐标

取 $X$ 的有限有序仿射开覆盖 $\mathcal U=(U_i)$，写 $U_{ij}=U_i\cap U_j$，依此记更高重交。两仿射开的交是其仿射积中由分离对角切出的闭子概形，所以各重交亦仿射。切层 $\mathcal T_X=\mathcal{H}om_{\mathcal O_X}(\Omega^1_{X/k},\mathcal O_X)$ 的截面是局部 $k$-导子。导子从环延拓到局部化的规则为 $D(f^{-1})=-f^{-2}D(f)$，因此仿射上可用坐标环的导子来计算。光滑时微分层是有限局部自由层，故 $\mathcal T_X$ 拟凝聚；这里使用光滑映射的标准性质（[Stacks Project, Tag 00T1](https://stacks.math.columbia.edu/tag/00T1)）。对此覆盖，拟凝聚层的 Čech 同调计算层上同调（[Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)）。下文把限制到相应交集的符号省略，采用
$$
(\delta v)_{ij}=v_j-v_i,\qquad
(\delta d)_{ij\ell}=d_{j\ell}-d_{i\ell}+d_{ij}
\quad(i<j<\ell).
$$
一般 $\delta$ 是逐个删去下标的交错和。每种删去两个下标的方式在 $\delta\delta$ 中出现两次、符号相反，故 $\delta^2=0$。

坐标取为从形变的局部结构层到平凡模型的同构 $\theta_i$。过渡 $g_{ij}=\theta_i\theta_j^{-1}$ 是从第 $j$ 张结构层坐标到第 $i$ 张的映射；同一交集上 $g_{ij}g_{j\ell}=g_{i\ell}$。反过来，给出满足这个条件、在特殊纤维上为恒等的过渡即可拼接：在任一开集上取各张的截面族，要求 $s_i=g_{ij}(s_j)$。这些族成一个层；在 $U_i$ 上，仅选第 $i$ 张的截面就确定其余张在交集上的截面，三重交条件保证一致。于是拼好的环层在 $U_i$ 上确为平凡模型，是平坦的 $R$-概形；换局部坐标 $\theta_i\mapsto a_i\theta_i$ 就让 $g_{ij}$ 变成 $a_i g_{ij} a_j^{-1}$。

**定理 16.2（一阶分类）。** 在 $R_\varepsilon=k[\varepsilon]/(\varepsilon^2)$ 上，带标记形变的同构类与 $H^1(X,\mathcal T_X)$ 自然一一对应，平凡形变对应零。任一这类形变的带标记自同构群与 $H^0(X,\mathcal T_X)$ 的加法群同构。

**证明。** 对交集坐标环 $A_{ij}$，一个模 $\varepsilon$ 为恒等的 $R_\varepsilon$-代数自同构必在 $A_{ij}$ 上写成 $f\mapsto f+\varepsilon d_{ij}(f)$。乘法保持性恰是 $d_{ij}(fh)=f d_{ij}(h)+h d_{ij}(f)$，即导子条件。反过来 $\mathrm{id}+\varepsilon d_{ij}$ 是自同构，逆取负号，复合对应导子的和。由命题 16.1 所有形变都有这种局部坐标；过渡的乘法恒等恰是 $\delta d=0$。

换坐标 $a_i=\mathrm{id}+\varepsilon v_i$ 使 $d_{ij}$ 变为 $d_{ij}+v_i-v_j$。不同 $d$ 给同构形变，当且仅当存在这样的局部同构，因而等价关系正是相差 $\delta v$。对一个已经固定的形变，同一个条件变成 $v_i=v_j$ 在所有交集上成立；光滑切层的层性质使其恰来自全局导子，复合仍对应加法。由仿射覆盖的 Čech 比较得到所述 $H^1$ 和 $H^0$。$\square$

## 16.3　两张图可算出零，也可算出一个参数

**射影直线。** 在 $\mathbf P^1_k$ 上取坐标 $x$ 与 $w=x^{-1}$。交集上 $\partial_w=-x^2\partial_x$，所以两端可用的系数分别为 $k[x]$ 与 $x^2k[x^{-1}]$，均相对于 $\partial_x$ 而写。两空间的和覆盖所有 Laurent 单项式，故 $H^1=0$；其交是 $\operatorname{span}_k\{1,x,x^2\}$，故 $H^0$ 有三个基方向。这里没有非平凡的一阶形变，却有非恒等的一阶自同构。

**一条光滑双覆盖曲线。** 设 $\operatorname{char}k\ne2$。取两张仿射图
$$
A_0=k[x,y]/(y^2-x^3+x),\qquad
A_\infty=k[w,z]/(z^2-w+w^3),
$$
在 $x,w$ 各自可逆处按 $w=x^{-1}$、$z=x^{-2}y$ 拼成 $E$。两边的二次关系按此代换相合，反代给出逆。依坐标 $x,w$ 有到 $\mathbf P^1_k$ 的有限态射：两坐标环各对底坐标环有基 $1,y$ 或 $1,z$。有限态射是仿射态射，而仿射态射的对角在底的每个仿射开上对应满射 $B\otimes_A B\to B$，故该态射分离；再与分离的射影直线到 $k$ 的态射复合，得 $E$ 分离。三次多项式的根是 $0,\pm1$，且在这些根处导数都不为零；因此第一张上 $2y$ 和 $3x^2-1$ 生成单位理想，第二张的对应条件也成立。由单方程的 Jacobian 判据，两张图均光滑。

第一张上取微分 $\omega$，分别在 $2y$ 或 $3x^2-1$ 可逆处写作
$$
\omega=\frac{dx}{2y}=\frac{dy}{3x^2-1}.
$$
等式来自微分后的方程；两种表达各在相应的开集上生成微分层。第二张上用 $-dw/(2z)$ 与 $-dz/(1-3w^2)$ 作同样的定义，和第一张在交集上一致；例如 $dw=-x^{-2}dx$、$z=x^{-2}y$。因此 $\omega$ 处处生成微分层，其对偶导子 $D$ 处处生成 $\mathcal T_E$。在第一张有 $D(x)=2y,\ D(y)=3x^2-1$，第二张有 $D(w)=-2z,\ D(z)=3w^2-1$。

于是可直接用函数的 Laurent 系数来计算切层上同调。在交集上，每个函数唯一写成 $u(x)+v(x)y$，其中 $u,v\in k[x,x^{-1}]$。$A_0$ 给两部分的非负幂；$A_\infty$ 在第一部分给非正幂，而在 $y$ 的系数上只给不高于 $-2$ 的幂，因为 $z=x^{-2}y$。所以
$$
H^0(E,\mathcal T_E)=k D,\qquad
H^1(E,\mathcal T_E)=k\,[(x^{-1}y)D].
$$
例如把两张平凡的双数图用 $\mathrm{id}+\varepsilon(x^{-1}y)D$ 拼接，所得形变并不平凡：$x^{-1}y$ 这一项不能从任一张图上减掉。下一章要问的是：这类交集上的参数已经选定后，能否沿一个更厚的底继续拼接？

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 在 $k[x,x^{-1}]\otimes_k R_\varepsilon$ 上，设 $\sigma(x)=x+\varepsilon(x^{-2}+2x)$。求 $\sigma(x^{-1})$ 和 $\sigma^{-1}(x)$，说明指定 $\sigma(x)$ 为什么已足以确定一个自同构。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 在 $\mathbf P^1_k$ 上，用 $d_{0\infty}=(x^{-3}+x+x^5)\partial_x$ 拼接一阶形变。分别在两张图上给出局部换坐标，使新过渡为恒等；第二张请用 $w$ 写出。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 设 $B=R_\varepsilon[x]/(x^2-\varepsilon)$。证明 $B$ 平坦，但不是其特殊纤维 $k[x]/(x^2)$ 的带标记平凡形变。指出命题 16.1 的哪个条件不能去掉。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 在本章的 $E$ 上，以 $(x^{-1}y+x^{-2}y+x^2)D$ 作过渡导子。给出明确的局部换坐标，将它化到 $H^1$ 基代表，并写出归一后过渡对 $x$ 的作用。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 对 $\mathbf P^1_k$，把矩阵
$$
\begin{pmatrix}1+\varepsilon a&\varepsilon b\\ \varepsilon c&1+\varepsilon d\end{pmatrix}
$$
当作齐次坐标变换，计算其在 $x$ 图的作用。验证所有全局一阶自同构都可这样得到，并确定哪类矩阵给恒等作用。

</div>
