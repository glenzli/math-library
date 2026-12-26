# 第四十二章　原问题、对偶问题与 Douglas–Rachford 不动点的精确配对

前面的章节已经研究最大单调算子的解算子、反射分裂与不动点。本章从纯 Hilbert 空间几何出发，将分裂法所求的不动点分解为原变量与一个对偶变量。这个配对比只说原问题有解更精确：一个原解可能对应不止一个对偶解，而分别属于两个解集的元素一般也不能随意配对。我们给出完整代数关系，为下一章的特殊情形作准备。

## 42.1　由和包含式产生的两变量方程

设 $H$ 为实 Hilbert 空间，$A,B:H\rightrightarrows H$ 为最大单调算子。沿用记号 $\operatorname{gra}A=\{(x,u):u\in Ax\}$，逆算子定义为 $x\in A^{-1}u$ 当且仅当 $u\in Ax$。原问题为
$$
 0\in Ax+Bx,\qquad
 Z=\{x\in H:0\in Ax+Bx\}.
 \tag{42.1}
$$
其中和是 Minkowski 和，意味着存在 $u\in Ax,v\in Bx$ 且 $u+v=0$。于是定义共同的解对集合
$$
 \mathcal S=\{(x,u):u\in Ax,\ -u\in Bx\}.
 \tag{42.2}
$$
其第一坐标投影恰为 $Z$，第二坐标投影记为 $K$。以下引入符号变换
$$
 B^{-\otimes}(u)=-B^{-1}(-u)
   =\{-x:-u\in Bx\}.
$$
于是对偶问题写为
$$
 0\in A^{-1}u+B^{-\otimes}u,\qquad
 K=\{u\in H:0\in A^{-1}u+B^{-\otimes}u\}.
 \tag{42.3}
$$
这里第二个集合确实与 (42.2) 的第二坐标投影相同：若对偶包含式成立，可取 $x\in A^{-1}u$ 及 $-y\in B^{-\otimes}u$ 使 $x-y=0$，则 $u\in Ax,-u\in Bx$；反向直接代入。这个写法称为 Attouch–Théra 对偶形式。逆算子及在输入输出同时反号的算子操作均保持最大单调性，因为它们是可逆的图变换并保持单调内积。因此 (42.3) 仍是两个最大单调算子的和包含式，但无需假定和算子本身最大单调。

由上述等价，原问题有解当且仅当对偶问题有解，亦当且仅当 $\mathcal S\ne\varnothing$。这三个存在性命题共享同一组解对，并不要求 $Z,K$ 可任意交叉配对。

## 42.2　固定点状态恰好编码完整解对

固定 $\gamma>0$。分别记 $J_{\gamma A}=(I+\gamma A)^{-1}$ 与 $J_{\gamma B}=(I+\gamma B)^{-1}$，相应反射为 $R_{\gamma A}=2J_{\gamma A}-I$、$R_{\gamma B}=2J_{\gamma B}-I$。最大单调性保证这两个解算子在全空间单值、牢固非扩张；这是第4章 Minty 定理的结论。定义
$$
 T=\frac12(I+R_{\gamma B}R_{\gamma A}).
 \tag{42.4}
$$
对于任意 $z$，设
$$
 x=J_{\gamma A}z,\quad
 u=(z-x)/\gamma,\quad
 y=J_{\gamma B}(2x-z).
$$
由解算子定义，$u\in Ax$、$(2x-z-y)/\gamma\in By$，而展开两个反射得 $Tz=z-x+y$。

**定理 42.1（不动点与原对偶解对的双射）。** 映射
$$
 (x,u)\mapsto x+\gamma u
 \tag{42.5}
$$
是从 $\mathcal S$ 到 $\operatorname{Fix}T$ 的双射，其逆为
$$
 z\mapsto
 \left(J_{\gamma A}z,\frac{z-J_{\gamma A}z}{\gamma}\right).
 \tag{42.6}
$$

**证明。** 若 $Tz=z$，则上面的展开给 $y=x$，由两个解算子关系得 $u\in Ax$ 及 $(2x-z-x)/\gamma=-u\in Bx$。因此 (42.6) 属于 $\mathcal S$ 且满足 (42.5)。

反向若 $(x,u)\in\mathcal S$，置 $z=x+\gamma u$，由 $u\in Ax$ 得 $x=J_{\gamma A}z$。又 $2x-z=x-\gamma u$ 且 $-u\in Bx$，故 $J_{\gamma B}(2x-z)=x$。代入展开得 $Tz=z$。这不仅证明满射，而且两个公式互为逆，故为双射。证毕。

由此 $J_{\gamma A}(\operatorname{Fix}T)=Z$，而 $(I-J_{\gamma A})(\operatorname{Fix}T)/\gamma=K$。分裂的状态 $z$ 不是一般的原解本身，也不总是对偶解；必须使用上述适当的解算子投影来分别读取两个变量。

## 42.3　所有已经配好的解对之间有正交差

**引理 42.2（配对差的正交性）。** 若 $(x,u),(y,v)\in\mathcal S$，则
$$
 \langle x-y,u-v\rangle=0.
 \tag{42.7}
$$
所以
$$
 \|(x+\gamma u)-(y+\gamma v)\|^2
 =\|x-y\|^2+\gamma^2\|u-v\|^2 .
 \tag{42.8}
$$

**证明。** 因 $(x,u),(y,v)\in\operatorname{gra}A$，单调性给 $\langle x-y,u-v\rangle\ge0$；又 $(x,-u),(y,-v)\in\operatorname{gra}B$，单调性给同一个内积不超过零。故为零，展开平方范数即得 (42.8)。证毕。

这正意味着不动点状态与带权乘积空间 $H\times H$（范数平方为 $\|x\|^2+\gamma^2\|u\|^2$）中的配对空间之间形成等距对应。尤其在原对偶解对已存在时，不动点集合、解对集合的距离关系可以无损互换。

反射 $R_{\gamma A},R_{\gamma B}$ 非扩张，复合仍非扩张，再与恒等映射平均得到的 $T$ 非扩张。其不动点集合闭且凸：连续性给闭性；若 $p,q$ 都是不动点，$r=(1-t)p+tq$（$0<t<1$），非扩张性给
$\|Tr-p\|\le t\|p-q\|$、$\|Tr-q\|\le(1-t)\|p-q\|$。三角不等式使两界同时取等，Hilbert 空间三角等号及这两个距离说明 $Tr$ 位于 $p,q$ 之间指定位置 $r$；若 $p=q$ 同样成立。因此不动点集合凸。这个论证不会自动把 $Z,K$ 变成任意交叉配对的集合。

## 42.4　为什么不能任意把原解和对偶解拼在一起

考虑 $H=\mathbb R^2$ 以及九十度旋转线性映射 $S(x_1,x_2)=(-x_2,x_1)$。取 $A=S,B=-S$。因 $\langle x,Sx\rangle=0$，两算子均单调；又 $I\pm S$ 可逆（$(I+S)(I-S)=2I$），由 Minty 定理均最大单调。

这时 $A+B=0$，所以 $Z=H$。由 (42.2)，$\mathcal S=\{(x,Sx):x\in H\}$；因 $S$ 可逆，$K=H$。但 $\mathcal S$ 不是 $H\times H$，因为 $x=0$ 只能配 $u=S0=0$。例如 $(0,(1,0))$ 的两个坐标分别在 $Z,K$ 中，却不是解对。

相反，对任意两个已配好的解对 $(x,Sx),(y,Sy)$，仍有 $\langle x-y,S(x-y)\rangle=0$，满足引理42.2。可见“已配好解对之间的差正交”与“不同原解、对偶解可以任意配对”差别很大。下一章将加入一个明确的单调算子性质，恰好消除此障碍。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 证明当 $A=B=0$（在每点均取单值零）时，原解集、对偶解集、解对集合分别为何，并给出 $T$。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 在 $H=\mathbb R$ 取 $A(x)=x-1$、$B(x)=2x+1$，求唯一原对偶解对及 $\gamma=1$ 时的分裂不动点。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 对任意最大单调 $A,B$，若两个不动点 $z,w$ 满足 $J_{\gamma A}z=J_{\gamma A}w$，说明能否从中推出 $z=w$。给出允许两个不动点不同的例子。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 对本章的 $A=S,B=-S$，证明任意 $\gamma>0$ 时 $\operatorname{Fix}T=H$，并写出其逆配对映射。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 若 $\mathcal S$ 只有一个元素 $(x_*,u_*)$，证明不动点集合恰为 $\{x_*+\gamma u_*\}$。反向是否成立？

</div>
