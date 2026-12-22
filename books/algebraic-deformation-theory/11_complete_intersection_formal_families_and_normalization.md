# 第十一章　完全交的形式参数族与逐层归一

一阶 Jacobian 余核列出了局部坐标不能消掉的方向。把这些方向直接加在原方程上，能否得到一个涵盖所有更高阶形变的参数族？对仿射完全交，答案是肯定的：沿 Artin 底环的幂零层逐次比较，把这一层的误差拆成真实参数、换坐标和换方程三个部分，再分别处理。本章还区分覆盖全部形变与唯一参数化：第一件事成立，并不意味着高阶参数不会互相等价。

## 11.1　从一阶基选出相容的平坦族

设 $A=S/(f_1,\ldots,f_c)$ 是第十章的仿射完全交，$T^1=\operatorname{coker}J_f$ 在 $k$ 上有限维，维数为 $\mu$。选多项式列向量 $g^{(1)},\ldots,g^{(\mu)}\in S^c$，使它们在 $T^1$ 中的像为一组基。记 $T=k[[t_1,\ldots,t_\mu]]$、$\mathfrak t=(t_1,\ldots,t_\mu)$，写形式方程列
$$
\mathcal F(t)=f+\sum_{\ell=1}^{\mu}t_\ell g^{(\ell)},
\qquad
f=(f_1,\ldots,f_c)^{\mathsf T}.
\tag{11.1}
$$
在每一阶 $T/\mathfrak t^N$ 上，将这些方程视为多项式环里的方程。由定理 10.2，每个商对这一阶底环自由，且进一步模掉参数的高阶幂时互相相容。这里所说的**形式平坦族**就是这个相容系统，不另外断言把某种完备化后的环视为代数多项式环时的性质。给定局部 Artin $k$-代数 $R$，任选 $b_1,\ldots,b_\mu\in\mathfrak m_R$，将 $t_\ell$ 换成 $b_\ell$ 就给出此系统的一个 Artin 基底上的形变。

## 11.2　怎样在每一层移走误差

**定理 11.1（形式参数族覆盖 Artin 形变）。** 任意局部 Artin $k$-代数 $R$ 上给定特殊纤维标记的平坦形变，都与某个 $\mathcal F(b)$ 的商带标记同构，其中 $b_\ell\in\mathfrak m_R$。在双数上，$b_\ell/\varepsilon$ 唯一等于该形变在指定 $T^1$ 基下的坐标。

**证明。** 记 $\mathfrak m=\mathfrak m_R$、$P=R[x_1,\ldots,x_n]$。由定理 10.2，先选一组提升方程 $F$。在模 $\mathfrak m$ 的层上，$F=f=\mathcal F(0)$。假设在经过带标记换坐标和可逆换方程后，得到方程列仍记为 $F$，已满足
$$
F=\mathcal F(b)+D,\qquad D\in(\mathfrak m^sP)^c
$$
对某个 $s\ge1$。要提升到下一层，看 $D$ 模 $\mathfrak m^{s+1}$ 的像。由于 $\mathfrak m^s/\mathfrak m^{s+1}$ 被 $\mathfrak m$ 杀死，这份误差可视为带 $k$-向量系数的特殊纤维多项式。先模 $(f_1,\ldots,f_c)$，再模 Jacobian 的像，由 $g^{(\ell)}$ 的基性质，可以将其分解成
$$
D\equiv
\sum_{\ell}\Delta b_\ell g^{(\ell)}+J_f^{\mathrm{poly}}a+C f
\pmod{\mathfrak m^{s+1}P^c},
\tag{11.2}
$$
其中 $\Delta b_\ell\in\mathfrak m^s$，$a$ 是各项在 $\mathfrak m^sP$ 中的坐标列，$C$ 是各项在 $\mathfrak m^sP$ 中的 $c\times c$ 矩阵。$J_f^{\mathrm{poly}}$ 是未取商的 Jacobian 矩阵；最后的 $Cf$ 正是先模理想时丢掉的部分。

作代换 $\Psi:x_j\mapsto x_j-a_j$。它确实是多项式环自同构：作为线性映射，$\Psi-\mathrm{id}$ 把 $P$ 送入 $\mathfrak m^sP$，故误差算子幂零，有限几何级数给出线性逆；代数同态既然双射，其逆也自动是代数同态。因为 $2s\ge s+1$，代换的平方级误差消失在本层，且原来系数在 $\mathfrak m$ 中的项经代换新产生的误差也在 $\mathfrak m^{s+1}$ 中。因此 $\Psi(F)$ 在本层恰减去 $J_f^{\mathrm{poly}}a$。再左乘可逆矩阵 $I-C$ 改换方程：这不改生成的理想，在本层还恰减去 $Cf$。最后把 $b_\ell$ 更新为 $b_\ell+\Delta b_\ell$，(11.2) 表明新方程与 $\mathcal F(b)$ 在模 $\mathfrak m^{s+1}$ 下相同。

迭代到 $\mathfrak m^N=0$ 就得到精确的方程呈示。所有代换模 $\mathfrak m$ 为恒等，故标记保留。在双数上只有首层，第十章的分类和基性质给参数坐标的唯一性。$\square$

**推论 11.2（一阶参数个数已经最小）。** 任一在所有 Artin 底上覆盖这些形变的形式族，若其参数底是 $k[[u_1,\ldots,u_d]]$，则 $d\ge\mu$。

**证明。** 将候选族先限制到 $(u_1,\ldots,u_d)^2=0$ 的底，由定理 10.2 可写成 $f+\sum_j u_j h^{(j)}$。给双数底的参数只能取 $u_j=c_j\varepsilon$。由 (10.1)，它给出的类必在线性张成 $\{[h^{(1)}],\ldots,[h^{(d)}]\}$ 中。要覆盖整个 $\mu$ 维空间，至少需要 $\mu$ 个参数。$\square$

## 11.3　高阶参数一般不唯一

**例 11.3（两个不同的底环参数，同一个标记形变）。** 设 $\operatorname{char}k\ne2$，取 $A=k[x]/(x^2)$，可选族 $x^2-t=0$。在 $R=k[\varepsilon]/(\varepsilon^3)$ 上，$t=\varepsilon$ 与 $t'=\varepsilon+\varepsilon^2$ 是不同的参数。可是
$$
(1-\varepsilon/2)^2(\varepsilon+\varepsilon^2)=\varepsilon
$$
在 $R$ 中成立。因此将 $x$ 送到目标商中 $(1-\varepsilon/2)x$，给从 $x^2=\varepsilon$ 到 $x^2=\varepsilon+\varepsilon^2$ 的同构；它在特殊纤维上是恒等。这里一阶参数确实唯一，高阶参数却可被还原为恒等的坐标缩放改变。因此“该形式族覆盖全部形变”不能改写成“每个底态射唯一”。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 在 $\operatorname{char}k\notin\{2,3\}$ 时，为 $k[x,y]/(x^2,y^3)$ 选一组七维 $T^1$ 的多项式代表，写出相应的形式族。解释为何任意参数取 Artin 极大理想值后都平坦。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 设 $\operatorname{char}k\ne2$，在 $k[\varepsilon]/(\varepsilon^3)$ 上比较
$$
F_1=x^2+\varepsilon x+\varepsilon y+\varepsilon^2xy,\qquad
F_2=y^2+\varepsilon y.
$$
用两步显式坐标替换，把方程化为只在 $x^2,y^2$ 的 Jacobian 商基方向上含参数的形式。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 设 $R'\to R$ 是保持剩余域的满射，核 $J$ 满足 $\mathfrak m_{R'}J=0$。已知在 $R'[x]$ 中的一组提升方程模 $J$ 恰等于指定的 $\mathcal F(b)$。证明可用模 $J$ 为恒等的坐标代换与换方程矩阵，将其精确写成 $\mathcal F(b')$，其中 $b'$ 仍提升原 $b$。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 对 $A=k[x]/(x^m)$（$m\ge2$ 且 $m$ 在 $k$ 可逆），在 $R=k[\varepsilon]/(\varepsilon^3)$ 上比较 $x^m-\varepsilon$ 与 $x^m-(\varepsilon+a\varepsilon^2)$。给出具体的带标记同构，并说明它不与推论 11.2 矛盾。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 设 $f_1=x$、$f_2=y$，即 $A=k$。用 Jacobian 余核和定理 11.1 说明任意 Artin 底上的形变都为平凡形变。再直接在 $R=k[\varepsilon]/(\varepsilon^3)$ 上，用代换或消元验证 $(x+\varepsilon y,\ y+\varepsilon+\varepsilon^2x)$ 的商确为 $R$。

</div>
