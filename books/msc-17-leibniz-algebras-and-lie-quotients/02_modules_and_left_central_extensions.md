# 第二章　用李代数模构造和拆解扩张

给定一个李代数和它作用的向量空间，可以只让括号的第一个李代数元素作用在第二个输入的模坐标上。这项不对称的选择直接产生左 Leibniz 恒等式。反过来，如果一个扩张的核在左侧括号中总给出零，那么选定每个李商元素的一个线性代表后，计算中也只多出一张双线性的补偿表。下面把这张表的约束和更换代表的代价都算清楚。

## 2.1 单边的半直积构造

设 $\mathfrak g$ 为 $k$ 上李代数，$M$ 为向量空间，$\rho:\mathfrak g\to\operatorname{End}_k(M)$ 为李代数表示。记 $\rho(x)m$ 为 $x\cdot m$。于是
$$
[x,y]\cdot m=x\cdot(y\cdot m)-y\cdot(x\cdot m).
\tag{2.1}
$$
在 $L=\mathfrak g\oplus M$ 上定义
$$
[(x,u),(y,v)]=([x,y],x\cdot v).
\tag{2.2}
$$

**命题 2.1（单边半直积）。** 式 (2.2) 定义左 Leibniz 代数。其平方理想为 $0\oplus\mathfrak g M$，其中 $\mathfrak g M$ 是所有 $x\cdot u$ 的线性张成。李商同构于 $\mathfrak g\oplus(M/\mathfrak g M)$，其中第二项用零括号且与第一项交换。

**证明。** 对三个输入 $(x,u),(y,v),(z,w)$，第一坐标的左 Leibniz 恒等式就是 $\mathfrak g$ 上的恒等式。第二坐标的左边为 $x\cdot(y\cdot w)$，右边为 $[x,y]\cdot w+y\cdot(x\cdot w)$。它们相等恰是式 (2.1)。每个平方的第一坐标为零，第二坐标为 $x\cdot u$，故其线性张成正好是 $0\oplus\mathfrak g M$。商去该空间后，式 (2.2) 的第二坐标完全消失，第一坐标保持。由第一章的平方理想定理，所得就是所述李商。$\square$

若作用不为零，取 $x,u$ 使 $x\cdot u\ne0$ 就能得到一个非零平方。因此这个构造中，括号是李括号恰当且仅当作用为零。一个例子是 $\mathfrak g=ka$、$M=kb$，$a\cdot b=b$。式 (2.2) 正好给出[第一章](01_left_leibniz_identity_and_lie_quotient.md)的二维例子。Kinyon 将这种构造称为 demisemidirect product。[《Leibniz Algebras, Lie Racks, and Digroups》](https://doi.org/10.5802/jolt.439)

## 2.2 核落在左零化子时，截面产生的函数

设 $\pi:L\to\mathfrak g$ 是从左 Leibniz 代数到李代数的满线性保括号映射，其核已经标识为向量空间 $M$，且 $[M,L]=0$。后一个条件只控制核处在左因子时的括号。因为 $\pi$ 保括号，$\ker\pi$ 本身是双边理想。取线性截面 $s:\mathfrak g\to L$，即 $\pi s=\operatorname{id}$。可以任选 $\mathfrak g$ 的一组基，取其每个基元的原像，再线性延拓。

**定理 2.2（扩张的坐标公式）。** 对上述扩张，$x\cdot u=[s(x),u]$ 给出 $\mathfrak g$ 在 $M$ 上的李代数表示，与截面选择无关。定义
$$
f(x,y)=[s(x),s(y)]-s([x,y])\in M.
$$
则 $L$ 在坐标 $s(x)+u\leftrightarrow(x,u)$ 下的括号为
$$
[(x,u),(y,v)]_f=([x,y],x\cdot v+f(x,y)).
\tag{2.3}
$$
其条件为
$$
x\cdot f(y,z)+f(x,[y,z])
=f([x,y],z)+y\cdot f(x,z)+f(y,[x,z])
\tag{2.4}
$$
对所有 $x,y,z\in\mathfrak g$ 成立。反过来，给定任一李代数表示及满足式 (2.4) 的双线性 $f$，式 (2.3) 定义一个满足所述核条件的扩张。

**证明。** $[s(x),u]\in M$，因为 $M$ 为理想。更换 $s(x)$ 只差一个 $M$ 元素，由 $[M,L]=0$ 知它的左括号为零，所以作用与截面选择无关。用式 (1.1) 展开
$$
[s(x),[s(y),u]]-[s(y),[s(x),u]]
=[[s(x),s(y)],u]=[s([x,y]),u].
$$
最后一个等号因为两个左因子之差是 $f(x,y)\in M$。这正是表示条件 (2.1)。对两个元素 $s(x)+u,s(y)+v$ 展开括号，$u$ 的两项全为零，剩下 $[s(x),s(y)]+[s(x),v]$，于是得到 (2.3)。

在式 (1.1) 取三个截面元素，将各个括号按式 (2.3) 计算。第二坐标左边为 $x\cdot f(y,z)+f(x,[y,z])$。右边第一项为 $f([x,y],z)$，因为第二个输入 $(z,0)$ 的模坐标为零；第二项为 $y\cdot f(x,z)+f(y,[x,z])$。故式 (2.4) 必须成立。

反过来，按式 (2.3) 用任意 $(x,u),(y,v),(z,w)$ 核对恒等式，第一坐标由 $\mathfrak g$ 的李性质保住。第二坐标中，来自 $w$ 的项由表示条件 (2.1) 相等；余下各项正好是式 (2.4)，而 $u,v$ 都因处于内外括号的左侧模坐标而不进入结果。因此左 Leibniz 恒等式成立，第一坐标投影满射且保括号，核 $0\oplus M$ 的所有左括号为零。$\square$

这里的扩张核可以严格大于平方理想。定理 1.4 保证任何到李代数的映射都消去平方理想，并未要求核只含这些平方。

## 2.3 改截面与分裂条件

**命题 2.3（改变线性代表）。** 若新截面为 $s'(x)=s(x)+b(x)$，其中 $b:\mathfrak g\to M$ 为线性映射，则新函数为
$$
f'(x,y)=f(x,y)+x\cdot b(y)-b([x,y]).
\tag{2.5}
$$
相应地，$(x,u)\mapsto(x,u-b(x))$ 是由 $f$ 模型到 $f'$ 模型的同构，固定核和商上的标记。存在保括号的线性截面，当且仅当能用式 (2.5) 把 $f$ 改成零。

**证明。** 展开 $[s'(x),s'(y)]$，左边的新增 $b(x)$ 不贡献，因为它属于 $M$。唯一新增的括号是 $[s(x),b(y)]=x\cdot b(y)$。再减去 $s'([x,y])=s([x,y])+b([x,y])$ 得到式 (2.5)。同一个原代数元素可写成
$$
s(x)+u=s'(x)+(u-b(x)),
$$
所以改变坐标给出所述同构。它显然固定第一坐标以及第一坐标为零的元素。所有线性截面都与旧截面相差这样一个 $b$。而截面保括号的条件正是 $[s'(x),s'(y)]=s'([x,y])$，亦即 $f'=0$。$\square$

**例 2.4（一个只能保向量空间的截面）。** 取 $\mathfrak g=kt$ 及 $M=km$，作用为零，定义双线性 $f$ 使 $f(t,t)=m$。式 (2.4) 两边都为零，因为 $\mathfrak g$ 交换且作用为零。故它给出一个扩张，其中 $[(t,0),(t,0)]=(0,m)$。式 (2.5) 在此不改变 $f$，所以即使把 $(t,0)$ 改成任意其他提升，它的平方仍为 $(0,m)$，没有保括号的截面。

## 习题

[本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="leib-02-scalar-action">

**2.1。** 设 $\mathfrak g=kt$、$M=km$，且 $t\cdot m=\lambda m$，其中 $\lambda\in k$。对式 (2.2) 求平方理想和李商，分 $\lambda=0$ 与 $\lambda\ne0$ 两种情形。

</div>

<div data-mb-exercise="leib-02-same-space-lie-quotient">

**2.2。** 证明例 2.4 的平方理想等于全部核，并给出一个不依赖式 (2.5) 的不分裂证明。

</div>

<div data-mb-exercise="leib-02-invertible-action">

**2.3。** 设 $\mathfrak g=kt$，$M$ 上 $t$ 的作用为可逆线性算子 $T$。对任一双线性 $f:\mathfrak g^2\to M$，验证它满足式 (2.4)，并找出一个 $b$ 使 $f'=0$。

</div>

<div data-mb-exercise="leib-02-change-check">

**2.4。** 给定 $f'$ 如式 (2.5)，直接按两个模型的坐标公式核对 $(x,u)\mapsto(x,u-b(x))$ 保括号，指出负号选在哪里。

</div>

<div data-mb-exercise="leib-02-obstruction">

**2.5。** 取交换李代数 $\mathfrak g=ka\oplus kb$ 和 $M=k$，令 $a$ 的作用为恒等、$b$ 的作用为零。定义 $f(b,b)=1$ 而其他基元上的值为零。证明这虽给出了表示和双线性 $f$，但式 (2.3) 在所给数据下并不满足左 Leibniz 恒等式。

</div>
