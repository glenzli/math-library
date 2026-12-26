# 第一章　从主理想读出半群的层次

把同一台有限状态机器的两道变换接起来，可以使原先不同的状态合并。合并后的状态不能靠逆变换逐一复原，但还可以问哪两道变换能通过在右边接一道变换而互相得到。改成在左边接，答案可能不同。Green 关系把这些问题写成主理想的包含关系，用来描述半群中哪些元素处在同一层。

## 1.1 允许从一边或两边乘乘子

半群是带有结合乘法的非空集合 $S$。幺半群是带有双侧单位元的半群。若 $S$ 已有单位，记 $S^1=S$。否则加入新符号 $1$ 并规定 $1s=s1=s$ 与 $11=1$，所得幺半群记作 $S^1$。即使 $S$ 没有单位，也可以用 $S^1$ 让每个元素属于自己生成的主理想。

对 $a\in S$，定义三个包含 $a$ 的集合
$$
 R(a)=aS^1,\qquad L(a)=S^1a,\qquad J(a)=S^1aS^1.
\tag{1.1}
$$
它们分别是包含 $a$ 的最小右理想、左理想和双边理想。比如 $R(a)$ 中每个元素都形如 $au$。再乘一个 $s\in S$ 时，$(au)s=a(us)$ 仍在 $R(a)$ 中。任何包含 $a$ 的右理想都含 $a$ 和所有 $as$，因此包含 $R(a)$。

写 $a\mathcal R b$ 表示 $R(a)=R(b)$，等价地，可以找到 $u,v\in S^1$ 使 $b=au$ 且 $a=bv$。以同样方式由 $L(a)$ 和 $J(a)$ 定义 $\mathcal L$ 和 $\mathcal J$。这三者都是等价关系。再定义 $\mathcal H=\mathcal R\cap\mathcal L$。一对 $\mathcal H$ 等价元素既能以右乘互相得到，也能以左乘互相得到，证据乘子可以各不相同。

**例题 1.1（格点上的坐标分别控制两边）。** 取非空集合 $I,\Lambda$，在 $S=I\times\Lambda$ 上定义 $(i,\lambda)(j,\mu)=(i,\mu)$。三个元素相乘无论怎样加括号，都取第一个元素的第一坐标和最后一个元素的第二坐标，因此乘法结合。$(i,\lambda)S^1=\{i\}\times\Lambda$，$S^1(i,\lambda)=I\times\{\lambda\}$，且两边依次乘可得到任何坐标对。所以 $\mathcal R$ 固定第一坐标，$\mathcal L$ 固定第二坐标，每个 $\mathcal H$ 类是单点，只有一个 $\mathcal J$ 类。这种半群称为矩形带。它把一侧的回到原处与两侧的回到原处分得很清楚。

## 1.2 两次单侧移动可以交换顺序

定义 $a\mathcal D b$ 为存在 $c\in S$ 使 $a\mathcal R c$ 且 $c\mathcal L b$。这个定义暂时固定了先右后左的次序。

**命题 1.2（交换两侧的移动）。** 对任意半群 $S$，$a\mathcal D b$ 当且仅当存在 $d\in S$ 使 $a\mathcal L d$ 且 $d\mathcal R b$。因此 $\mathcal D$ 是包含 $\mathcal L,\mathcal R$ 的最小等价关系，且 $\mathcal D\subseteq\mathcal J$。

**证明。** 若 $c=au,\ a=cv,\ b=pc,\ c=qb$，取 $d=bv$。由 $d=pa$ 与 $a=qd$ 得 $a\mathcal L d$。由 $d=bv$ 与 $du=pau=pc=b$ 得 $d\mathcal R b$。把乘法倒转得到逆向蕴含，也就是在任一方向上交换两个相邻的异类步骤。由于 $\mathcal R$ 和 $\mathcal L$ 都自反，$\mathcal D$ 包含二者。反转一条两步路径再交换次序，得对称性。连接两条两步路径，中间的先左后右可交换次序，继而把相邻的两次右移动、两次左移动分别合并，得传递性。任何包含 $\mathcal R,\mathcal L$ 的等价关系必须包含两步路径的端点。最后每条单侧等价都蕴含双边主理想相等，故 $\mathcal D$ 包含于 $\mathcal J$。$\square$

**命题 1.3（Green 引理的一侧形式）。** 若 $b=au,\ a=bv$，则右乘 $u$ 给出 $\mathcal L$ 类 $L_a=\{x:x\mathcal L a\}$ 到 $L_b$ 的双射，逆映射为右乘 $v$。而且 $x\mathcal R xu$ 对每个 $x\in L_a$ 成立。

**证明。** 对 $x\in L_a$，写 $x=sa,\ a=tx$。于是 $xu=sb$ 且 $b=txu$，故 $xu\in L_b$。又 $(xu)v=s(au)v=sbv=sa=x$。对 $y\in L_b$，由 $y=s'b,\ b=t'y$ 得 $yv=s'a,\ a=t'yv$，以及 $(yv)u=y$。最后 $xu$ 由 $x$ 右乘得到，$x$ 又由 $xu$ 右乘得到，给出 $x\mathcal R xu$。$\square$

## 1.3 有限性怎样合并两种层次

**引理 1.4（幂列中的幂等元）。** 若 $M$ 是有限幺半群，$x\in M$，则存在正整数 $n$ 使 $x^{2n}=x^n$。

**证明。** 正幂无限而取值有限，故有 $x^q=x^{q+p}$，其中 $q,p\ge1$。右乘后可得 $x^j=x^{j+p}$ 对每个 $j\ge q$ 成立。选不小于 $q$ 的正整数 $n$ 且 $p\mid n$，沿着等式从指数 $n$ 走到 $2n$ 即可。$\square$

**定理 1.5（有限稳定性）。** 设 $S$ 为有限半群，$a,b\in S$。若 $a\mathcal J ab$，则 $a\mathcal R ab$。若 $a\mathcal J ba$，则 $a\mathcal L ba$。特别地，$\mathcal D=\mathcal J$。

**证明。** 由 $a\in S^1(ab)S^1$ 写出 $a=xaby$，令 $c=by$，有 $a=xac$。反复代入得到 $a=x^kac^k$ 对所有 $k\ge1$ 成立。选引理 1.4 给出的 $n$ 使 $x^{2n}=x^n$，则
$$
 x^na=x^{2n}ac^n=x^nac^n=a.
$$
于是 $a=ac^n=(ab)yc^{n-1}$，而 $ab\in aS^1$，所以 $a\mathcal R ab$。把乘法倒转得另一结论。两个结论对 $b=1$ 也成立，因为这时乘积等于 $a$。

若 $a\mathcal J b$，写 $a=ubv$，其中 $u,v\in S^1$。主理想的包含给出 $J(a)\subseteq J(bv)\subseteq J(b)=J(a)$，所以这三个集合相等。由两侧的有限稳定性得 $b\mathcal R bv$ 和 $bv\mathcal L a$，故 $b\mathcal D a$。结合命题 1.2 即得等式。$\square$

**反例 1.6（无限幺半群的单侧稳定性可失效）。** 在 $\mathbb N_0$ 的自映射幺半群中，以 $fg=f\circ g$ 为乘法。令 $s(n)=n+1$、$t(n)=\max(n-1,0)$。有 $ts=1$，所以 $1$ 与 $1s=s$ 生成同一个双边理想。但所有 $sg$ 的像都避开 $0$，因而 $1\notin sS$，$1$ 与 $s$ 不满足 $\mathcal R$。这说明定理中从双边等价退回到单侧等价的推论依赖条件。下一章将把有限集合上变换的主理想逐个算出来。

有限稳定性的标准表述可见 [Steinberg，〈A Theory of Transformation Monoids〉，§3，命题 3.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r164/pdf/0#page=13)。本章已证明使用到的结论。

## 习题

[本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 设 $S$ 有三个元素并规定 $xy=x$。求全部五种 Green 等价类，说明 $S^1$ 在计算左主理想时如何起作用。再问该例因何不可能同时是幺半群。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 在由 $a$ 生成且满足 $a^4=a^2$ 的幺半群中，假定 $1,a,a^2,a^3$ 两两不同，计算所有主理想和全部五种等价类。哪些元素幂等？

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 证明 $\mathcal R$ 在任意半群上与左乘相容。设 $c_1,c_2$ 是两点集的两个常值映射，证明在该集合的自映射幺半群中，$\mathcal R$ 可与右乘不相容。提示可比较两个不同置换右乘 $c_1$ 的结果。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 设 $S$ 有限，$a\mathcal R b$。用命题 1.3 证明 $\mathcal L$ 类 $L_a,L_b$ 等大，并证明 $\mathcal H$ 类 $H_a,H_b$ 也等大。要求指出每一次应用关系的理由。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 在有限幺半群 $M$ 中，若 $pq=1$，用定理 1.5 证明 $qp=1$。进而证明当两个元素的乘积可逆时，这两个元素各自可逆。

</div>
