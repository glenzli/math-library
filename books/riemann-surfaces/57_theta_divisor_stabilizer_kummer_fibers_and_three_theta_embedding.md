# 第五十七章　Theta 零点除子的稳定子、Kummer 纤维与三次幂嵌入

上一章的二层加法式得到 Kummer 映射，但是可分解的极化环面上，两个独立因子的符号反演会产生更多纤维点。本章先从准周期因子直接证明 Theta 零除子的平移稳定子平凡；在零除子不可约且约化这一明确条件下，再利用二层加法式求出完整纤维。最后通过三个适当平移的 Theta 函数的乘积构造射影嵌入，直接见到截面如何区分点和方向。

## 57.1 零除子的平移稳定子

仍令 $A=\mathbb C^g/\Lambda$，$\Lambda=\mathbb Z^g+\Omega\mathbb Z^g$，$\theta$ 为第五十四章的标准 Theta 函数，记 $\mathcal D$ 为其在 $A$ 中的零除子（包含重数）。它非空：否则 $\theta$ 给线丛 $L$ 一个处处不消失的截面，从而 $L$ 平凡，与第五十四章非零第一 Chern 类矛盾。

**命题 57.1。** 若 $a\in A$ 满足 $\mathcal D+a=\mathcal D$ 作为有效除子，则 $a=0$。

**证明。** 选提升 $a\in\mathbb C^g$。由于两个分子的零除子相同，商

$$
 R(z)=\theta(z+a)/\theta(z)
$$

在 $\mathbb C^g$ 上延拓为处处非零整函数。这里使用全纯除子的局部表达：同一个零除子的两个局部方程相差全纯单位，因此商在零集中也可延拓且不为零。商的准周期性为

$$
 R(z+m)=R(z),\qquad
 R(z+\Omega l)=e^{-2\pi il^Ta}R(z),
 \quad m,l\in\mathbb Z^g.
 \tag{57.1}
$$

从而每个 $\partial_{z_j}R/R$ 是双周期整函数，下降为紧连通复环面上的全纯函数，故为常数。设这些常数组成向量 $b$，则 $R(z)=C e^{b^Tz}$，因为 $R(z)e^{-b^Tz}$ 的全部偏导为零。实周期给 $e^{b_j}=1$，故 $b=2\pi in$、$n\in\mathbb Z^g$。将其代入虚周期式得

$$
 e^{2\pi il^T(\Omega n+a)}=1\qquad(l\in\mathbb Z^g),
$$

利用 $\Omega^T=\Omega$ 及逐个取标准基 $l$，得到 $\Omega n+a\in\mathbb Z^g$。因此提升 $a$ 属于 $\Lambda$，故环面上的点 $a=0$。证毕。

该结论不要求零除子不可约；但若只知道零集作为集合被平移保持而不含重数，要应用上述证明，就需额外保证除子重数也保持。

## 57.2 二层纤维与不可约性

**定理 57.2。** 若 $\mathcal D$ 不可约且约化，则第五十六章的二层映射 $\mathcal K$ 的纤维集合恰为反演轨道，即

$$
 \mathcal K(x)=\mathcal K(y)
 \quad\Longleftrightarrow\quad y=x\ \text{或}\ y=-x
 \quad\text{于 }A.
 \tag{57.2}
$$

**证明。** 反向已由偶性 (56.4) 给出。若 $\mathcal K(x)=\mathcal K(y)$，选任意格提升，则无基点性保证存在非零复常数 $c$ 使 $\Theta_\epsilon(x)=c\Theta_\epsilon(y)$ 对全部 $\epsilon$ 成立。乘 $\Theta_\epsilon(w)$ 后求和，由 (56.1)，

$$
 \theta(x+w)\theta(x-w)=c\,\theta(y+w)\theta(y-w)
 \quad\text{对任意 }w .
 \tag{57.3}
$$

标准 Theta 是偶函数（原格和重标 $n\mapsto-n$），所以把两侧看成 $w$ 的零除子，得

$$
 (\mathcal D-x)+(\mathcal D+x)
       =(\mathcal D-y)+(\mathcal D+y).
 \tag{57.4}
$$

每个平移后的除子仍不可约且约化，所以由有效除子的不可约分解唯一性，$\mathcal D-x$ 必等于右边两个不可约除子之一（若两个重合，按重数理解）。于是 $\mathcal D$ 的某个平移 $x-y$ 或 $x+y$ 稳定整个除子。命题 57.1 迫使该平移是零，故 $x=\pm y$。证毕。

此处结论只关于纤维集合，并不自动给出商空间的局部嵌入性或全部奇异性分类，尤其在反演的固定点处仍需要分析。对于上一章分块矩阵的环面，$\theta$ 是两个函数的乘积，零除子可约，(57.4) 中不可约分解无法按整块 Theta 除子匹配，因此不与多点纤维例子矛盾。

## 57.3 三次幂 Theta 截面的平移乘积构造

对任意 $a,b\in\mathbb C^g$，考虑整函数

$$
 s_{a,b}(z)=\theta(z+a)\theta(z+b)\theta(z-a-b).
 \tag{57.5}
$$

当 $z\mapsto z+m$，三个因子不变；当 $z\mapsto z+\Omega l$，三个因子各乘 $e^{-\pi il^T\Omega l-2\pi il^T(z+\text{对应平移})}$。平移之和为零，所以相乘正好给

$$
 s_{a,b}(z+\Omega l)
 =e^{-3\pi il^T\Omega l-6\pi il^Tz}s_{a,b}(z).
 \tag{57.6}
$$

即 $s_{a,b}$ 为 $H^0(A,L^3)$ 的截面。不能不顾平移之和随意乘三个偏移 Theta，否则得到的可能是 $L^3$ 再张量某个平坦线丛，而不再是本章固定的截面空间。

对任意 $x\in A$，可以选 $a$ 使 $x+a\notin\mathcal D$，再选 $b$ 使 $x+b\notin\mathcal D$ 且 $x-a-b\notin\mathcal D$。后两个条件只需避开两个真解析子集的并集，其补集非空（每个真解析子集无内部，有限并集亦无内部）。于是 $s_{a,b}(x)\ne0$，证明 $L^3$ 无基点。由第五十五章 $\dim H^0(A,L^3)=3^g$，得到三层射影映射

$$
 \mathcal T:A\longrightarrow\mathbb P^{3^g-1}.
$$

## 57.4 分离点和切向量

现继续假定 $\mathcal D$ 不可约且约化。给定两个不同点 $x,y\in A$，则两个平移除子 $\mathcal D-x,\mathcal D-y$ 不相同，否则按命题 57.1 会得到 $x=y$。不可约且约化的两个除子不同，故其支撑不相同，且整个前者不能包含于后者（同维不可约解析集包含即相等）。所以存在 $a$ 使 $x+a\in\mathcal D$、$y+a\notin\mathcal D$。再选 $b$ 避开使 $y+b$ 或 $y-a-b$ 落在 $\mathcal D$ 中的两个真解析子集。于是 (57.5) 在 $x$ 为零而在 $y$ 非零。这表明三层截面的射影映射能够区分任意两个不同点。

进一步对每个非零切向量 $v\in T_xA\simeq\mathbb C^g$，需要某个三层截面在 $x$ 消失但沿 $v$ 一阶导数非零。先证明存在 $\mathcal D$ 的光滑点 $q$，使平移不变向量 $v$ 不切于该除子。若 $v$ 切于全部光滑点，则它在除子光滑部分定义局部全纯向量场；其局部流就是 ambient 平移 $q\mapsto q+tv$（局部 ODE 解的唯一性）。取一个光滑点附近的小开片，对于充分小的复数 $t$，平移会将该开片的更小开片送入 $\mathcal D$。故不可约解析除子 $\mathcal D$ 与 $\mathcal D-tv$ 有共同的非空相对开片；由解析恒等性和不可约性，它们作为约化除子相等。命题 57.1 给 $tv=0$ 于 $A$，对所有足够小 $t$ 成立；格离散迫使 $v=0$，矛盾。

因此取这样的 $q$，选择 $a=q-x$，则 $\theta(x+a)=0$，且因除子约化、光滑及不切，$\partial_v\theta(x+a)\ne0$（提升点或线丛局部标架的非零因子不影响此性质）。再选 $b$ 使其余两个因子在 $x$ 非零。得到

$$
 s_{a,b}(x)=0,\qquad
 \partial_v s_{a,b}(x)=\partial_v\theta(x+a)\,
        \theta(x+b)\theta(x-a-b)\ne0 .
 \tag{57.7}
$$

这是所需的切向量分离。由于另有三层截面 $s_0(x)\ne0$，在对应的射影仿射坐标中，$s_{a,b}/s_0$ 的导数沿 $v$ 非零，所以 $\mathcal T$ 为浸入。

**定理 57.3。** 在 $\mathcal D$ 不可约且约化的条件下，$L^3$ 的完整线性系定义全纯嵌入 $A\hookrightarrow\mathbb P^{3^g-1}$。

**证明。** 上述论证证明映射处处有定义、单射且浸入。紧源与 Hausdorff 目标上的连续单射为到像的同胚；结合全纯浸入的局部嵌入性质，得到全局全纯嵌入。证毕。

一般主极化 Abel 簇上 $3\Theta$ 很 ample 的更广结论还包括可约 Theta 除子情形；这里的证明明确假设不可约且约化，并没有使用或证明所有主极化环面的这一额外情形。

**推论 57.4（Jacobian 的二层与三层映射）。** 设 $X$ 是亏格 $g\ge1$ 的紧连通黎曼曲面，并取 $J(X)$ 上由归一周期矩阵配出的 Theta 线丛 $L$。则
$$
\begin{aligned}
\mathcal K:J(X)&\longrightarrow\mathbb P^{2^g-1}
       &&\text{恰把每个反演轨道 }\{x,-x\}\text{ 映为一点},\\
\mathcal T:J(X)&\longrightarrow\mathbb P^{3^g-1}
       &&\text{为全纯嵌入}.
\end{aligned}
$$
**证明。** 由[定理 54.2](54_riemann_theta_automorphy_principal_polarization_and_elliptic_zero.md)，此时 $\mathcal D$ 的支撑是次数 $g-1$ 的有效除子的 Abel–Jacobi 像的一次平移，且 $\mathcal D$ 不可约、约化。故定理 57.2 和定理 57.3 的假设均成立。

## 习题

<div data-mb-exercise="ch57-ex01">

**练习 57.1。** 若整函数 $R$ 处处不为零且满足 (57.1)，用其对数导数证明 $a\in\Lambda$，并解释正定 $\operatorname{Im}\Omega$ 保证格离散的重要性。

</div>

<div data-mb-exercise="ch57-ex02">

**练习 57.2。** 假定 $\mathcal D$ 不可约且约化。若 $\mathcal K(z)=\mathcal K(0)$，利用 (57.4) 证明 $z=0$ 于环面。

</div>

<div data-mb-exercise="ch57-ex03">

**练习 57.3。** 一般三个平移 $a,b,c$ 的 Theta 乘积具有何种虚周期因子？若要求这个具体整函数满足标准 $L^3$ 的准周期性，需对 $a+b+c$ 加什么条件？

</div>

<div data-mb-exercise="ch57-ex04">

**练习 57.4。** 对不同的 $x,y$，说明为何可以先选平移 $a$ 使 $x+a$ 落入 Theta 除子而 $y+a$ 不落入，再选择 $b$ 完成点分离。

</div>

<div data-mb-exercise="ch57-ex05">

**练习 57.5。** 在 $g=1$ 时，Theta 除子是一个单根点，直接用 (57.5) 构造在任意指定点 $x$ 具有单零点的三层截面，说明切向分离。

</div>

[查看本章题解](SOLUTIONS.md#第五十七章)
