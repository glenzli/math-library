# 第二十六章　CAT(0) 空间的 Δ 收敛与 Fejér 单调性

严谨地证明迭代有界，并不等于已经拿到一个收敛子列。例如在无限维空间里，彼此正交的单位向量始终离原点一个单位，又完全没有范数收敛的子列。度量空间没有线性泛函可用于定义弱收敛，但前面已经有另一种从尾部提取位置的办法：求渐近中心。本章要求这个中心在任何抽取规则下都相同，然后用它补上近端迭代和非扩张平均中的紧性缺口。这个补充并不把弱收敛冒充成距离收敛；上面的单位向量正好能检验区别。

## 26.1　有界序列的渐近中心与 Δ 收敛

在完备 $\operatorname{CAT}(0)$ 空间 $X$ 中，对有界序列 $\boldsymbol{x}=(x_n)$ 写
$$
R_{\boldsymbol{x}}(z)=\limsup_{n\to\infty}d(x_n,z),\qquad
r(\boldsymbol{x})=\inf_{z\in X} R_{\boldsymbol{x}}(z).
$$
按第十七章，渐近半径函数恰有一个最小点 $c(\boldsymbol{x})$。它还有定量的唯一性：平方距离的测地强凸性传给 $R_{\boldsymbol{x}}^2$；对从 $c(\boldsymbol{x})$ 到 $z$ 的分点应用最小性，再把分点参数趋零，得到
$$
R_{\boldsymbol{x}}(z)^2\ge r(\boldsymbol{x})^2+
d\bigl(c(\boldsymbol{x}),z\bigr)^2 .
\tag{26.1}
$$
若每个无限子列的渐近中心均为 $p$，就称 $x_n$ **$\Delta$-收敛**到 $p$，写成 $x_n\xrightarrow{\Delta}p$。只求全列中心不够：正负交替的两个点有共同的中点中心，但分别只取一种符号，中心会换到另一个位置。

**定理 26.1（有界序列必有 $\Delta$-收敛子列）。** 设 $\boldsymbol{x}$ 有界。在它里面存在一个子列 $\boldsymbol{y}$，其任意无限子列的渐近半径和中心都与 $\boldsymbol{y}$ 相同。

**证明。** 令 $\boldsymbol{x}^{(1)}=\boldsymbol{x}$，并对每条嵌套子列定义
$$
s_j=\inf\{r(\boldsymbol{v}):\boldsymbol{v}\text{ 是 }\boldsymbol{x}^{(j)}\text{ 的无限子列}\}.
$$
从 $\boldsymbol{x}^{(j)}$ 选出 $\boldsymbol{x}^{(j+1)}$，使其半径至多 $s_j+2^{-j}$。数列 $s_j$ 不降，并统一不超过任一包含全列的闭球半径，故趋于 $s$。从第 $j$ 条嵌套子列选一个原下标比上次大的项，组成对角子列 $\boldsymbol{y}$。它与其任意无限子列 $\boldsymbol{v}$ 都最终包含在每条 $\boldsymbol{x}^{(j)}$ 里。删去有限项不改变半径，而抽子列只会让每一点的上极限距离变小，因此
$$
s_j\le r(\boldsymbol{v})\le r(\boldsymbol{x}^{(j)})\le s_{j-1}+2^{1-j}\qquad(j\ge2).
$$
这也适用于 $\boldsymbol{v}=\boldsymbol{y}$，故所有半径等于 $s$。在 $c(\boldsymbol{y})$ 处，$R_{\boldsymbol{v}}$ 不超过 $R_{\boldsymbol{y}}$ 的最小值 $s$，因而同样取到最小值。中心唯一，证毕。

**希尔伯特空间对照。** 在希尔伯特空间里，对有界序列，这个定义恰好等价于通常的弱收敛。若 $x_n$ 弱收敛到 $p$，对任何子列展开
$$
\|x_n-z\|^2=\|x_n-p\|^2+\|z-p\|^2-2\operatorname{Re}\langle x_n-p,z-p\rangle .
$$
上极限距离平方在 $p$ 唯一最小。反过来，若某个向量 $h$ 对应的实部没有趋零（复空间也可用 $ih$ 测虚部），换符号后可抽取使 $\operatorname{Re}\langle x_n-p,h\rangle\ge\varepsilon>0$ 的子列。令 $z=p+\varepsilon h/\|h\|^2$，此子列对 $z$ 的平方距离逐项至少比对 $p$ 小 $\varepsilon^2/\|h\|^2$，与中心为 $p$ 矛盾。特别地，$\ell^2$ 的标准基 $\Delta$-收敛于零，但范数恒等于一。

## 26.2　闭凸集的 Δ 闭性

设 $C$ 为非空闭测地凸集。若 $z_n\in C$ 且 $z_n$ 有界，则其渐近中心 $p$ 在 $C$ 内。否则令 $q=P_Cp$，第十二章的投影勾股不等式对每个 $z_n$ 给出 $d(z_n,q)^2\le d(z_n,p)^2-d(p,q)^2$；取上极限，中心 $p$ 的半径还能严格缩小，矛盾。

若 $x_n\xrightarrow{\Delta}p$ 且 $\liminf_n d(x_n,C)=0$，抽取一条到 $C$ 距离趋零的子列，并用 $P_Cx_n$ 代替它。替换前后的距离读数逐项只差至多 $d(x_n,C)$，所以其渐近半径函数完全相同；由上一段，$p\in C$。特别地，若 $f:X\to(-\infty,+\infty]$ 下半连续且测地凸，则
$$
f(p)\le\liminf_{n\to\infty} f(x_n).
\tag{26.2}
$$
若右边是 $+\infty$ 无须证明；否则每个比右边大的有限 $a$ 都可抽到子列落在闭凸子水平集 $\{f\le a\}$ 中，再令 $a$ 下降。即使假设右边为 $-\infty$，这个论证也会强迫 $f(p)\le a$ 对每个实数 $a$ 成立，从而排除这种情况。这里靠的是凸性保证子水平集对这种极限封闭，不是普通距离下半连续本身足够。

## 26.3　Fejér 单调性与全序列 Δ 收敛

对非空集合 $F$，若每个 $p\in F$ 的距离序列 $d(x_n,p)$ 不增，就称 $\boldsymbol{x}$ 对 $F$ 是 Fejér 单调的。若它的每个 $\Delta$-收敛子列的极限都在 $F$，则整列 $\Delta$-收敛到 $F$ 中一点。证明分两步。先取一条 $\Delta$-收敛子列，设其中心为 $p\in F$。如果另一条也 $\Delta$-收敛而中心为 $q\in F$，设全列的距离极限分别为 $L_p,L_q$，则在两条子列上应用 (26.1)，得到 $L_q^2\ge L_p^2+d(p,q)^2$ 和反向式，只能 $q=p$。

还要处理一个任意子列 $\boldsymbol{u}$，不能假定它已经 $\Delta$-收敛。它含有 $\Delta$-收敛子列，中心必是 $p$。若 $\boldsymbol{u}$ 的中心为 $z\ne p$，由 (26.1) 有 $R_{\boldsymbol{u}}(z)^2<L_p^2$；而从 $\boldsymbol{u}$ 抽取只会减小 $z$ 的上极限距离，不能改变 $p$ 的距离极限 $L_p$。这与所抽子列以 $p$ 为中心矛盾。因此所有子列都以 $p$ 为中心，恰是所需结论。

**推论 26.2（两种迭代的弱收敛）。**
1. 若非扩张映射 $T:X\to X$ 有不动点，且第十七章的平均迭代满足 $\sum_n\alpha_n(1-\alpha_n)=+\infty$，则它 $\Delta$-收敛于某个不动点。
2. 若 $f$ 满足第二十四章的近端假设且有最小点，$\sum_n\lambda_n=+\infty$，则第二十五章的近端迭代 $\Delta$-收敛于某个最小点。

**证明。** 第一项中设 $c$ 是任一子列的中心。由残差 $d(x_n,Tx_n)\to0$ 及非扩张性，$d(x_n,Tc)\le d(x_n,Tx_n)+d(x_n,c)$，所以 $Tc$ 的上极限距离不超过中心 $c$ 的；中心唯一，故 $Tc=c$。第二项中沿任一 $\Delta$-收敛子列应用 (26.2) 与函数值收敛，其极限即为最小点。两项都满足上面的 Fejér 判据，且没有要求有界闭球紧致。若还要求常规距离收敛，就必须另利用上一章的紧性、强凸性或下一章那样的定量误差界。

## 习题

<div data-mb-exercise="ch26-ex01" data-mb-answer="ch26-ex01-answer">

**练习 26.1。** 在树上取相距六的两点 $a,b$，序列依次重复 $a,b,a,b,\ldots$。求全列的渐近半径与中心；列出三条拥有不同半径或中心的子列，说明为什么全列不 $\Delta$-收敛。

</div>

<div data-mb-exercise="ch26-ex02" data-mb-answer="ch26-ex02-answer">

**练习 26.2。** 在 $\ell^2$ 中固定 $p$，取 $x_n=p+e_n$。从平方距离直接求每个无限子列的渐近半径函数，且说明没有范数收敛子列。

</div>

<div data-mb-exercise="ch26-ex03" data-mb-answer="ch26-ex03-answer">

**练习 26.3。** 在任意完备 $\operatorname{CAT}(0)$ 空间，设非空闭凸集 $C$ 包含 $c$。已知 $x_n\xrightarrow{\Delta}p$ 且 $\liminf_n d(x_n,C)=0$。用投影证明 $p\in C$，并在希尔伯特空间中给一个仅有 $\limsup_n d(x_n,C)>0$ 仍不妨碍结论的例子，或证明这种例子不存在。

</div>

<div data-mb-exercise="ch26-ex04" data-mb-answer="ch26-ex04-answer">

**练习 26.4。** 取平面中的 $x_n=(-1)^n(2,0)$，$F=\{(0,0)\}$。验证 Fejér 性和全列渐近中心，再指出整列判据的哪一条失败。

</div>

<div data-mb-exercise="ch26-ex05" data-mb-answer="ch26-ex05-answer">

**练习 26.5。** 在 $\ell^2$ 取 $f(x)=\sum_{j\ge1}2^{-j}|x_j|^2/2$，步长固定为 $\lambda>0$。算出 $x_n$ 的各分量；证明每个给定初值都在范数上趋零，但不存在独立于初值的单步收缩因子 $q<1$。

</div>
