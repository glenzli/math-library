# 第三十二章　删点 Tychonoff 矩形的非正规性与伪紧性

上一章建立了半开不可数序数区间上连续度量值函数的最终恒定性。取两个序数闭区间的积，并去除其公共最大坐标点，构造删点 Tychonoff 矩形。该空间为局部紧 Hausdorff 伪紧空间，但不是正规空间。本章利用两个序数方向的不同共尾性，证明其分离性质、紧性和紧化结论。

## 32.1　序数区间的积与删点构造

沿用 $K=[0,\omega_1]$，设 $S=[0,\omega]$（自然数连同它们的极限点 $\omega$），取紧 Hausdorff 积空间
$$
T=K\times S,\qquad p=(\omega_1,\omega),\qquad X=T\setminus\{p\}.
\tag{32.1}
$$
$X$ 称为删点 Tychonoff 矩形。两个因子由命题 31.1 都紧 Hausdorff，有限积仍紧 Hausdorff。$X$ 是它的开子空间，因此由紧 Hausdorff 空间的正则性和局部紧性对开子空间的遗传性，$X$ 局部紧 Hausdorff、完全正则（例如用紧 Hausdorff 空间的 Urysohn 分离函数再限制到子空间）。

记删去公共端点后的两个边集为
$$
A=\{\omega_1\}\times[0,\omega),\qquad
B=[0,\omega_1)\times\{\omega\}.
\tag{32.2}
$$
二者不交，且在 $X$ 中各自闭：它们分别是完整的闭竖边、闭横边与 $X$ 的交。其中 $A$ 按子空间拓扑是可数无穷离散集，而 $B$ 同胚于上一章的 $L$。

## 32.2　闭边集与非正规性

**定理 32.1（删点矩形不正规）。** $X$ 中两个闭集 $A,B$ 不能用不相交的开邻域分开。

**证明。** 设 $U\subseteq X$ 是包含 $A$ 的任一开集。对每个有限序数 $n<\omega$，点 $(\omega_1,n)$ 属于 $U$，且 $n$ 在第二因子中孤立。按积拓扑的邻域基，可取 $\alpha_n<\omega_1$ 使
$$
(\alpha_n,\omega_1]\times\{n\}\subseteq U .
$$
令 $\alpha=\sup_n\alpha_n$，由 (31.1) 亦严格小于 $\omega_1$。选 $\beta=\alpha+1<\omega_1$，则对每个 $n$，$(\beta,n)\in U$。然而在 $X$ 中序列 $(\beta,n)$ 收敛到 $(\beta,\omega)\in B$，因为第一坐标固定且第二因子的任一尾邻域均包含充分大的自然数。故 $\overline U^{\,X}\cap B$ 非空，其中闭包在 $X$ 内取。包含该点的每个开邻域 $V$ 都与 $U$ 相交，因而不能用与原开集不交的开邻域覆盖 $B$。证毕。

上述论证使用第一序数方向的不可数共尾性以及第二方向的可数性。若第一因子也换成普通收敛序列，各 $\alpha_n$ 的上确界可以等于被删除端点的第一坐标，故不再能进行上述反证。

## 32.3　非可数紧性与连续实函数的延拓

$A$ 是闭的可数无穷离散子空间。由可数紧性对闭子空间的遗传性（将补集加入开覆盖即可证明），由此否定了 $X$ 的可数紧性。同样，序列 $(\omega_1,n)$ 没有任何收敛子列：在 $T$ 中整列唯一的极限是删去的角 $p$，所有子列也如此。故 $X$ 不序列紧。

**定理 32.2（连续实函数的唯一延拓）。** 若 $f:X\to\mathbb R$ 连续，则存在唯一连续延拓 $\widehat f:T\to\mathbb R$。故 $X$ 为伪紧空间，即所有连续实值函数有界。

**证明。** 对每一行 $n<\omega$，限制到 $[0,\omega_1)\times\{n\}$ 后，由上一章连续度量值函数的最终恒定定理，存在 $\alpha_n<\omega_1$ 使 $f(\beta,n)=c_n$ 对所有 $\alpha_n\leq\beta<\omega_1$ 成立。再由该行在末端 $(\omega_1,n)$ 的连续性，$f(\omega_1,n)=c_n$。横边 $B$ 也同胚于 $L$，故存在 $\alpha_\omega<\omega_1$ 与 $c_\omega$ 使 $f(\beta,\omega)=c_\omega$ 对 $\beta\geq\alpha_\omega$ 成立。

对这可数多个恒定尾段的下界取上确界 $\alpha=\sup_{j\in S}\alpha_j$，仍满足 $\alpha<\omega_1$。固定 $\beta=\alpha+1$，由第二坐标方向上的连续性，
$$
c_n=f(\beta,n)\longrightarrow f(\beta,\omega)=c_\omega .
$$
现在定义 $\widehat f(p)=c_\omega$。对任意 $\varepsilon>0$，取 $n_0$ 使所有 $n\geq n_0$ 都有 $|c_n-c_\omega|<\varepsilon$。在删去点的积邻域 $(\alpha,\omega_1]\times(n_0,\omega]$ 中，除延拓点本身外，所有点的函数值都等于相应的行常数 $c_j$，故与 $c_\omega$ 相距小于 $\varepsilon$。因此延拓在该点连续。$X$ 在 $T$ 中稠密，所以延拓唯一；最后 $\widehat f$ 在紧空间 $T$ 上连续，必有界，故 $f$ 有界。证毕。

因此伪紧性不能推出可数紧性，即使空间局部紧并且 Hausdorff。这并不与完全正则空间伪紧性的局部有限开集族判据矛盾：$A$ 虽在 $X$ 中闭离散，但为每个短边点选取只含这一短边点的开邻域 $U_n\ni(\omega_1,n)$ 后，由定理 32.1 的同一方法取共同的 $\beta>\sup_n\alpha_n$（$\beta<\omega_1$），使每个 $(\beta,n)\in U_n$。由于 $(\beta,n)\to(\beta,\omega)\in X$，该极限点的任一邻域都与无穷多个 $U_n$ 相交；这些开集因各自恰含一个不同的短边点而彼此不同，故此邻域族不可能局部有限。

## 32.4　一点紧化与 Stone–Čech 紧化的一致性

**推论 32.1（一点紧化与 Stone–Čech 紧化）。** 删点空间 $X$ 的一点紧化与 Stone–Čech 紧化均可取为 $T$，自然嵌入均为包含映射。

**证明。** 因为 $T$ 紧 Hausdorff，且 $X$ 稠密、余下只有一个点，延拓点的每个开邻域的补集是 $X$ 中紧集，反之 $X$ 中紧集在 $T$ 中闭，故其补为延拓点的开邻域。因而符合一点紧化的定义。

再设紧 Hausdorff 目标 $Y$ 与连续映射 $g:X\to Y$。用连续 $[0,1]$ 值函数将 $Y$ 嵌入某个 $[0,1]^I$ 中（第二十三章给出的分离函数嵌入），目标像在 Hausdorff 积空间中由于紧性而闭（按第二十三章的求值嵌入）。对 $g$ 的每个坐标函数，定理 32.2 给唯一延拓到 $T$；延拓的值仍属于 $[0,1]$，因为 $X$ 稠密且 $[0,1]$ 在实直线中闭。将各坐标延拓合成为到积空间的连续映射，上述 $Y$ 的闭嵌入像在积映射下的原像为闭集，且含稠密的 $X$，所以整个 $T$ 的像仍落在这一闭子空间内。与到 $Y$ 的嵌入逆映射复合，得到唯一的连续延拓。这验证了 Stone–Čech 紧化的泛延拓性质。证毕。

这个结论不需要 $X$ 正规，事实上定理 32.1 已经证明它不是。可由不交开集分离任意两个不交闭集，与连续实值函数可延拓到一点紧化，是不同的性质。

## 习题

[查看本章题解](SOLUTIONS.md#第三十二章)

<div data-mb-exercise="ch32-ex01" data-mb-answer="ch32-ex01-answer">

**练习 32.1（两个闭边集的紧性）。** 对 (32.2) 的两条边证明它们在 $X$ 中均闭且都不紧，并判断各自是否可数紧。

</div>

<div data-mb-exercise="ch32-ex02" data-mb-answer="ch32-ex02-answer">

**练习 32.2（非可数紧性的开覆盖证明）。** 不借助可数紧性的闭遗传性，直接构造 $X$ 的一个可数开覆盖，证明没有有限子覆盖。

</div>

<div data-mb-exercise="ch32-ex03" data-mb-answer="ch32-ex03-answer">

**练习 32.3（有限短边子集的开集分离）。** 固定 $m<\omega$，令 $A_m=\{\omega_1\}\times[0,m]$。构造不相交开集分别包含 $A_m$ 和 $B$。说明为什么不能直接将该构造推广至所有 $m$。

</div>

<div data-mb-exercise="ch32-ex04" data-mb-answer="ch32-ex04-answer">

**练习 32.4（紧化点的唯一延拓值）。** 若连续函数 $f:X\to\mathbb R$ 在 $A$ 上的值为 $f(\omega_1,n)=1/(n+1)$，求其在 $\omega_1$ 方向的横边恒定尾值及紧化点的延拓值，并证明。

</div>

<div data-mb-exercise="ch32-ex05" data-mb-answer="ch32-ex05-answer">

**练习 32.5（紧化点邻域的紧集补）。** 对任意 $\alpha<\omega_1$、$m<\omega$，求角的积邻域 $(\alpha,\omega_1]\times(m,\omega]$ 在 $T$ 中的补集；证明它是 $X$ 中紧集。再证明任一 $X$ 中紧集均包含于这种补集中。

</div>
