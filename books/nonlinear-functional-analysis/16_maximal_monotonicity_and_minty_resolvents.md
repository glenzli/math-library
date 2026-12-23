# 第十六章　从多值单调关系取出一条可迭代的规则

在第十五章里，把一点投影到闭凸集上，虽然边界可以有角，最近点仍然唯一。再往前一步，我们会遇到本身就允许多个输出的单调关系：例如绝对值函数在零点的斜率可以取整个区间。直接要求这样的关系输出一个下一点，往往没有意义；把它和恒等映射相加后再求逆，却可能处处得到唯一答案，而且结果具有比非扩张更强的几何约束。本章要证明哪一个图的完备性恰好保证这种现象。关键不是额外假设光滑，而是在反射坐标里把“还能添一点”还原为若干闭球可以相交。

## 16.1 允许多值，但两组输出必须合拍

设 $H$ 是实 Hilbert 空间。把关系 $A:H\rightrightarrows H$ 看成图 $\mathcal G(A)=\{(x,u):u\in A(x)\}$，空的点不属于定义域。

**定义 16.1（单调与极大）。** 若图中任意两点 $(x,u),(y,v)$ 都满足 $\langle x-y,u-v\rangle\ge0$，称 $A$ 单调。若一个单调图不能被任何严格更大的单调图包含，称它极大单调。等价地，若一对 $(x,u)$ 和图中每一点都满足上述不等式，那么这对坐标必须已经在图内。极大指图包含关系，不是给输出寻找一个最大数。

对 $\lambda>0$，在集合 $D_\lambda=\operatorname{ran}(I+\lambda A)=\{x+\lambda u:(x,u)\in\mathcal G(A)\}$ 上，尝试定义 $J_\lambda z=x$，其中 $z=x+\lambda u$。

**命题 16.2（预解式与反射）。** 若 $A$ 单调，则 $J_\lambda=(I+\lambda A)^{-1}$ 在 $D_\lambda$ 上是单值的，且满足坚定非扩张不等式
$$
\|J_\lambda z-J_\lambda w\|^2
\le\langle J_\lambda z-J_\lambda w,z-w\rangle.
$$
这等价于反射映射 $R_\lambda=2J_\lambda-I$ 在 $D_\lambda$ 上非扩张。

**证明。** 取 $z=x+\lambda u,w=y+\lambda v$。单调性给 $\langle x-y,z-w\rangle=\|x-y\|^2+\lambda\langle x-y,u-v\rangle\ge\|x-y\|^2$。若 $z=w$，得到 $x=y$ 且 $u=v$，所以定义不依赖选择。一般情形给所需不等式。展开 $\|2(J_\lambda z-J_\lambda w)-(z-w)\|^2$，它不超过 $\|z-w\|^2$ 恰好是同一不等式。反射坐标中的非扩张性，不应错理解为原关系中的各个输出本身必然非扩张。

## 16.2 延长一条非扩张映射，只缺一个可取值点

**引理 16.3（Hilbert 空间的单点非扩张延拓）。** 设 $D\subseteq H$，$R:D\to H$ 非扩张，$z_0\notin D$。存在 $b_0\in H$，使 $\|b_0-Rz\|\le\|z_0-z\|$ 对每个 $z\in D$ 成立。

**证明。** 若 $D$ 空，任取 $b_0$。先选有限个 $a_i\in D$，写 $b_i=Ra_i,\ \rho_i=\|z_0-a_i\|$。考虑 $g(y)=\max_i(\|y-b_i\|^2-\rho_i^2)$。把 $y$ 正交投影到这些 $b_i$ 张成的有限维子空间只会减少每一项，而 $g(y)\to\infty$ 当 $\|y\|\to\infty$，故在有限维子空间上取到最小点 $y_\ast$。它在所有达到最大值的活跃中心 $b_i$ 的凸包中。否则取 $q$ 为 $y_\ast$ 在该凸包上的投影；沿 $q-y_\ast$ 走一点，每个活跃项的一阶变化严格负，因为投影不等式给 $\langle y_\ast-b_i,q-y_\ast\rangle\le-\|y_\ast-q\|^2$。未活跃项与最大值有严格间隙，有限多个，足够小的移动量仍不能把它们升至原最大值，这与极小矛盾。

写 $y_\ast=\sum_i \theta_i b_i$，只给活跃中心分配非负权重，且 $\sum_i\theta_i=1$。平方范数恒等式及非扩张性给
$$
\begin{aligned}
g(y_\ast)
&=\tfrac12\sum_{i,j}\theta_i\theta_j\|b_i-b_j\|^2
  -\sum_i\theta_i\|z_0-a_i\|^2\\
&\le\tfrac12\sum_{i,j}\theta_i\theta_j\|a_i-a_j\|^2
  -\sum_i\theta_i\|z_0-a_i\|^2
=-\bigl\|z_0-\textstyle\sum_i\theta_i a_i\bigr\|^2\le0.
\end{aligned}
$$
所以任意有限批闭球 $\overline B(Rz,\|z_0-z\|)$ 都有公共点。固定其中一只，由 Hilbert 空间的反身性，闭球弱紧，且所有球在弱拓扑下闭（范数弱下半连续）。在这只球内用有限交性质，得到所有球的公共点 $b_0$。

## 16.3 值域满，当且仅当图已经不能再补点

**定理 16.4（Minty 满射与表示）。** 对单调关系 $A$，下列条件等价：
1. $A$ 极大单调；
2. 对某个 $\lambda>0$，$\operatorname{ran}(I+\lambda A)=H$；
3. 对所有 $\lambda>0$，$\operatorname{ran}(I+\lambda A)=H$。

此外，给定定义在全空间的坚定非扩张映射 $J:H\to H$ 和任意 $\lambda>0$，存在唯一的极大单调关系使 $J=(I+\lambda A)^{-1}$。

**证明。** 假设 $A$ 极大单调（因此图非空）。固定 $\lambda>0$。若有 $z_0\notin D_\lambda$，用引理 16.3 将 $R_\lambda$ 延到 $z_0$，取值 $b_0$；因此加入 $J_\lambda(z_0)=(z_0+b_0)/2$ 后，坚定非扩张不等式仍成立。令 $x_0=(z_0+b_0)/2$、$u_0=(z_0-x_0)/\lambda$。命题 16.2 的不等式反过来说明这对点和原图每一点单调相关，所以极大性迫使 $(x_0,u_0)$ 属于原图。但这将使 $z_0=x_0+\lambda u_0\in D_\lambda$，矛盾。因此任一 $\lambda$ 都给满值域。

反过来，假定某一 $\lambda$ 满射。若 $(x,u)$ 和原图中每一点都单调相关，取 $(y,v)$ 在图内使 $y+\lambda v=x+\lambda u$，则
$$
0\le\langle x-y,u-v\rangle=-\|x-y\|^2/\lambda.
$$
因此 $x=y,u=v$，得到极大性。最后，从给定的全域映射 $J$ 出发，定义图为所有 $(Jz,(z-Jz)/\lambda)$ 的集合。坚定非扩张不等式展开为单调性；构造使 $I+\lambda A$ 满射，所以它是极大单调的。图的每对坐标可由 $z=x+\lambda u$ 和 $J$ 反推，故图唯一。经典满射原型可参见 [Minty 的原论文](https://doi.org/10.1215/S0012-7094-62-02933-2)。

**例题 16.5（多值斜率给出软阈值）。** 数轴上定义 $A(x)=\{1\}$ 当 $x>0$、$A(x)=\{-1\}$ 当 $x<0$，在 $x=0$ 处取 $[-1,1]$。求 $J_\lambda$ 并判断 $A$ 是否极大单调。

**解。** 图上的输出随输入非降，因此单调。当 $z>\lambda$ 时解为 $x=z-\lambda>0$，当 $z<-\lambda$ 时解为 $x=z+\lambda<0$，中间区域则可取 $x=0$，因为 $z/\lambda\in[-1,1]$。于是
$$
J_\lambda z=\operatorname{sign}(z)(|z|-\lambda)_+.
$$
每个 $z$ 都有解，Minty 定理给出极大单调性。若把 $A(0)$ 只规定为 $\{0\}$，图仍单调却不再极大，且在 $0<|z|\le\lambda$ 时无解。把角点允许的范围删掉，会直接丢掉预解式的整段输入。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 在实轴上取 $A(x)=ax+b$。给出它单调的条件，在此条件下求预解式并证明极大性。

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 只在 $[0,1]$ 上令 $A(x)=\{0\}$，其余坐标不在图内。这是极大单调关系吗？指出预解式在哪些输入上未定义，并写出两种不同的极大单调扩张。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 在 $\mathbb R^2$ 上令 $A(x_1,x_2)=(-x_2,x_1)$。证明它单调，求 $J_\lambda$ 及其精确 Lipschitz 常数。$J_\lambda$ 严格压缩能否推出 $A$ 强单调？

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 对 Hilbert 空间中的非空闭凸集 $C$，定义 $N_C(x)=\{u:\langle u,y-x\rangle\le0,\ y\in C\}$（$x\in C$），域外取空。直接用度量投影证明 $N_C$ 极大单调，并给出其预解式。

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 对 $Jz=\theta z$、$0\le\theta\le1$，核对坚定非扩张不等式，并给出固定 $\lambda>0$ 时对应的关系 $A$；特别说明 $\theta=0$ 的多值图。

</div>
