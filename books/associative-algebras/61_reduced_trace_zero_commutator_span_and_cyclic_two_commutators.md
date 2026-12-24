# 第六十一章　零约化迹与加法交换子：循环代数中两个交换子已经足够

在全矩阵代数中，交换子的迹总为零。对于一般中心单代数，相应的条件应当是约化迹为零。借助上一章的非退化约化迹配对，可以不用选择矩阵单位，直接证明零约化迹元素恰为所有加法交换子的线性张成空间。但线性张成不意味着每个这样的元素本身就是一个交换子。为了给出更具体的表示，本章进一步利用分离子域的中心化子分解，并在循环代数中证明每个零约化迹元素都是至多两个明确交换子的和。

## 61.1 交换子空间及其迹正交补

设 $F$ 为域，$A$ 为有限维中心单 $F$ 代数，次数 $n$，继续采用第五十九章的有限 Galois 分裂域假设。定义加法交换子
$$
 [a,b]=ab-ba\qquad(a,b\in A),
$$
记所有这类元素的 $F$ 线性张成空间为
$$
 [A,A]_{\mathrm{add}}=\operatorname{span}_F\{ab-ba:a,b\in A\}.
$$
这里是一个向量子空间，不是预先要求对任意左右乘法稳定的双边理想。由于 $[\lambda a,b]=\lambda[a,b]$，其元素也恰为有限个交换子的和（每项的系数可吸收到第一个变量中）。

第六十章已经证明，配对
$$
 B_A(x,y)=\operatorname{Trd}(xy)
$$
是非退化对称 $F$ 双线性型。对任意子空间 $W\subseteq A$，令 $W^\perp$ 表示该配对下的正交补。非退化性使得 $A\to A^*$ 的配对同构成立，从而
$$
 \dim_F W+\dim_F W^\perp=\dim_F A,\qquad
 (W^\perp)^\perp=W.
$$
这是有限维线性代数：$W^\perp$ 对应线性对偶中消去 $W$ 的全部泛函，而这种泛函的维数等于全空间维数减去 $\dim W$。

**定理。** 有
$$
 \boxed{[A,A]_{\mathrm{add}}^\perp=Z(A)=F1,qquad
 [A,A]_{\mathrm{add}}=\ker\operatorname{Trd}.}
 \tag{61.1}
$$

**证明。** 对任意 $x,a,b\in A$，由约化迹循环性得到
$$
 \begin{aligned}
 B_A(x,[a,b])
 &=\operatorname{Trd}(xab-xba)\\
 &=\operatorname{Trd}(xab-axb)
 =B_A(xa-ax,b).
 \end{aligned}
$$
如果 $x$ 正交于所有交换子，则对每个 $a$ 和每个 $b$，有 $B_A(xa-ax,b)=0$，非退化性迫使 $xa-ax=0$。故 $x$ 与所有 $a$ 交换，属于中心。反之若 $x$ 在中心，上式显然为零，得到第一个等式。取正交补，利用配对非退化，
$$
 [A,A]_{\mathrm{add}}=(F1)^\perp
 =\{x:B_A(x,1)=0\}=\ker\operatorname{Trd}.
$$
证毕。

这给出交换子空间的余维恰为一，而约化迹在任意特征下都是非零泛函。即使 $\operatorname{char}F\mid n$，导致 $\operatorname{Trd}(1)=n=0$，该等式仍然有效；此时单位元自身可以是有限个加法交换子的和。不能用除以 $n$ 的方式把代数元素直接分解成标量与零迹部分。

## 61.2 固定第一个变量时的交换子方程

给 $c\in A$，定义线性映射 $\operatorname{ad}_c:A\to A$，$x\mapsto[c,x]$。其核是中心化子 $C_A(c)$，即与 $c$ 交换的全部元素。由迹循环性，对于任意 $x,y\in A$，
$$
 B_A([c,x],y)=\operatorname{Trd}(cxy-xcy)
            =-B_A(x,[c,y]).
$$
因此 $y$ 正交于 $\operatorname{im}\operatorname{ad}_c$ 当且仅当 $B_A(x,[c,y])=0$ 对每个 $x$ 成立，由非退化性即 $[c,y]=0$。所以
$$
 \boxed{\operatorname{im}\operatorname{ad}_c=C_A(c)^\perp.}
 \tag{61.2}
$$
固定 $c$ 的交换子方程 $[c,x]=z$ 可解当且仅当 $z$ 正交于整个中心化子，而不仅是零约化迹。当存在一个解 $x_0$ 时，全部解为 $x_0+C_A(c)$。这是直接的线性空间结论：两解之差在核中，而在一个解上加核元素不改变像。

若 $c$ 是中心标量，中心化子为整个 $A$，其正交补为零，固定交换子只能给出零。若 $c$ 的中心化子维数较小，像空间就较大，但一般仍比零迹超平面小。这些结论也说明改变 $c$ 或允许多个交换子相加为何可能显著扩大可表示范围。

## 61.3 分离子域给出一个真正的直和分解

假设 $E=F[c]\subseteq A$ 是有限分离子域，$[E:F]=e$。中心化子 $C_A(c)$ 恰为 $C_A(E)$，因为和 $c$ 交换就和它的多项式及所有可逆多项式值的逆交换。上一章在包含所有嵌入的分裂域 $L$ 上，将矩阵表示空间分为
$$
 V=\bigoplus_{\tau\in\operatorname{Hom}_F(E,L)}V_\tau,
$$
其中 $c$ 在 $V_\tau$ 上是标量 $\tau(c)$，各空间维数相同。由于 $c$ 为本原元，分离性意味着各 $\tau(c)$ 两两不同。矩阵的块空间 $\operatorname{Hom}_L(V_\eta,V_\tau)$ 上，$\operatorname{ad}_c$ 的作用是乘标量 $\tau(c)-\eta(c)$。于是它在对角块上为零，每个非对角块上均可逆。

因此扩张到 $L$ 之后，中心化子是所有对角块的直和，交换子像是所有非对角块的直和，两者交为零、和为全代数。由于核和像均是有限维线性映射得到的子空间，域扩张保持它们的维数和交维数（可用矩阵秩验证），所以底域上也有
$$
 \boxed{A=C_A(E)\oplus[c,A]}
 \tag{61.3}
$$
作为 $F$ 向量空间的直和，其中 $[c,A]$ 表示固定 $c$ 的交换子像。这不是说它们分别为双边理想或此分解为代数乘积。若 $z$ 为零约化迹元素，将其唯一写成 $z=z_0+[c,x]$，其中 $z_0\in C_A(E)$，则约化迹在交换子上为零，故 $\operatorname{Trd}(z_0)=0$。问题就转化为中心化子中的零迹元素如何表示。

若 $E$ 是满次数分离子域（$e=n$），中心化子为 $E$ 自身，且 $\operatorname{Trd}_A$ 在 $E$ 上等于 $\operatorname{Tr}_{E/F}$（由 (60.4)）。因此每个零约化迹元素都是一个固定 $c$ 的交换子加上一个 $E$ 中的域迹零元素。这是下一节循环代数表示的关键。

## 61.4 加法 Hilbert 90 的具体形式

设 $E/F$ 为循环 Galois 扩张，次数为 $n\ge1$，生成自同构为 $\sigma$。定义 $F$ 线性映射 $\sigma-1:E\to E$。其核为 $F$（固定域），因此像维数为 $n-1$。又因为对任意 $y\in E$，
$$
 \operatorname{Tr}_{E/F}(\sigma(y)-y)
 =\sum_{i=0}^{n-1}\sigma^{i+1}(y)
  -\sum_{i=0}^{n-1}\sigma^i(y)=0,
$$
其像含于域迹的核。域迹是非零泛函：第六十章已说明分离扩张的域迹配对非退化，如果域迹恒为零，该配对也恒为零，矛盾。因此核的维数恰为 $n-1$，维数比较得到
$$
 \boxed{\ker\operatorname{Tr}_{E/F}=\operatorname{im}(\sigma-1).}
 \tag{61.4}
$$
这就是循环扩张的加法 Hilbert 90。其证明不要求 $n$ 可逆。尤其当 $\operatorname{char}F$ 整除 $n$ 时，恒等元的域迹为零，但仍存在 $y$ 使 $\sigma(y)-y=1$（当 $n>1$）。例如 $\mathbb F_4/\mathbb F_2$ 中若 $\alpha^2+\alpha+1=0$，Frobenius $\sigma(\alpha)=\alpha^2=\alpha+1$，恰好有此现象。

## 61.5 循环代数的两交换子表示

设 $E/F$ 为次数 $n$ 的循环 Galois 扩张，生成元 $\sigma$，取 $b\in F^\times$。设 $A=(E/F,\sigma,b)$ 为第五十一章定义的循环代数，即
$$
 A=\bigoplus_{i=0}^{n-1} Eu^i,qquad
 ux=\sigma(x)u\ (x\in E),\qquad u^n=b.
$$
这是次数 $n$ 的中心单代数，$u$ 可逆，$E$ 为满次数分离子域。取一个本原元 $c\in E$（有限分离扩张的本原元定理），使 $E=F[c]$，因此 $c-\sigma^i(c)\ne0$ 对 $1\le i<n$。

**定理。** 任意 $z\in A$ 若 $\operatorname{Trd}(z)=0$，则存在 $v\in A,y\in E$ 使
$$
 \boxed{z=[c,v]+[u,yu^{-1}].}
 \tag{61.5}
$$

**证明。** 将 $z$ 按循环代数基唯一写为 $\sum_{i=0}^{n-1} z_i u^i$，$z_i\in E$。对 $i\ge1$，
$$
 [c,xu^i]=(c-\sigma^i(c))xu^i.
$$
因为差值是非零域元素，可令
$$
 v=\sum_{i=1}^{n-1}\frac{z_i}{c-\sigma^i(c)}u^i,
$$
于是 $[c,v]=\sum_{i=1}^{n-1}z_i u^i$。由于交换子约化迹为零，$z_0=z-[c,v]$ 仍是零约化迹元素。$E$ 为满次数子域，由 (60.4) 知其约化迹等于域迹，故 $\operatorname{Tr}_{E/F}(z_0)=0$。根据 (61.4)，存在 $y\in E$ 满足 $\sigma(y)-y=z_0$。而
$$
 [u,yu^{-1}]=uyu^{-1}-yu^{-1}u=\sigma(y)-y=z_0.
$$
相加即得 (61.5)。当 $n=1$ 时，$A=F$，约化迹为恒等，唯一零迹元素为零，两个交换子取零即可。证毕。

这说明循环代数中不必任意增加交换子数便可以表示所有零约化迹元素：一个交换子消去非对角（非零 $u$ 次数）部分，第二个交换子处理子域中的迹零部分。此处没有证明这些元素总能表示成单个交换子；那是更强的要求，不能从两个交换子表示直接推出。

在实四元数代数中取 $E=\mathbb C=\mathbb R[i]$、$u=j$、$\sigma$ 为复共轭、$b=-1$、$c=i$。对纯虚元素 $z=xi+yj+tk$，有 $z_0=xi$、$z_1=y+ti$，所以令
$$
 v=\frac{y+ti}{2i}j,\qquad y_0=-\frac{x}{2}i.
$$
那么 $[i,v]=yj+tk$，$[j,y_0j^{-1}]=xi$，即得到显式两交换子表示。它利用的是 $2i\ne0$ 与循环表示，而不是先假定一个具体纯虚元素的几何方向。

## 习题

<div data-mb-exercise="ch61-ex01">

在 $A=M_2(\mathbb F_2)$ 中证明单位元是一个交换子。核对其普通矩阵迹及约化迹，并说明它为何不与 (61.1) 矛盾。

</div>

<div data-mb-exercise="ch61-ex02">

设 $c=\operatorname{diag}(\lambda,\mu)\in M_2(F)$ 且 $\lambda\ne\mu$，明确写出固定 $c$ 的交换子方程 $[c,x]=z$ 的充要条件及所有解。

</div>

<div data-mb-exercise="ch61-ex03">

在 $\mathbb F_4/\mathbb F_2$ 中，取 $\alpha^2+\alpha+1=0$、$\sigma(x)=x^2$。显式计算全部域迹和 $\sigma-1$ 的像，验证 (61.4)。

</div>

<div data-mb-exercise="ch61-ex04">

在实四元数中用 61.5 的方法把 $z=3i+2j-k$ 写成两个交换子的和，并直接核对。

</div>

<div data-mb-exercise="ch61-ex05">

设中心单代数 $A$ 的次数为八，$c$ 生成次数四的分离子域。求 $C_A(c)$ 与 $[c,A]$ 的 $F$ 维数；说明为何不能仅凭零约化迹判断固定 $c$ 的交换子方程总是可解。

</div>
