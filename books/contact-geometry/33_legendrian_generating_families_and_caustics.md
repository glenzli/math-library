# 第三十三章　一个函数为何能生成多条 Legendrian 分支，而前沿还有尖点

单个函数的一阶喷流只给每个底点一个高度和一个斜率，画不出位置重叠的两层前沿。可以为函数增加辅助变量，不直接使用所有变量值，只取每根纤维里的临界点。随着底点移动，临界点可能有好几个，也可能相遇。我们要检查这个过程什么时候仍从一个光滑浸入产生，以及如何仅用纤维 Hessian 判断底图何时失去普通的单值坐标。

## 33.1 只在辅助变量的临界处读取一阶喷流

设 $Q$ 是 $n$ 维光滑流形。它的[一阶喷流空间](05_legendrian_neighborhoods_and_one_jets.md)是 $J^1Q=T^*Q\times\mathbb R_z$，接触形式为 $\alpha=dz-p\,dq$。取光滑函数 $S(q,\xi)$，其中 $q\in Q$、$\xi\in\mathbb R^N$（也可只在这一乘积的开子集上定义）。写

$$
\Sigma_S=\{(q,\xi):\partial_\xi S(q,\xi)=0\},\qquad
i_S(q,\xi)=(q,\partial_qS(q,\xi),S(q,\xi)).
\tag{33.1}
$$

**定理 33.1（生成族的 Legendrian 浸入）。** 若映射 $\partial_\xi S$ 在其零集上导数满秩 $N$，则 $\Sigma_S$ 是 $n$ 维光滑流形，$i_S:\Sigma_S\to J^1Q$ 是 Legendrian 浸入。

**证明。** 满秩首先给出零集的余维为 $N$。在 $\Sigma_S$ 上，$dS-\partial_qS\,dq=\partial_\xi S\,d\xi=0$，故 $i_S^*\alpha=0$。还要检查 $i_S$ 是浸入。若切向量 $(\dot q,\dot \xi)$ 在 $di_S$ 下为零，先由底坐标得 $\dot q=0$。切于零集又给 $S_{\xi\xi}\dot \xi=0$，由 $p$ 坐标得 $S_{q\xi}\dot \xi=0$。两式合起来正是

$$
(d(\partial_\xi S))^{\mathsf T}\dot \xi=0 .
$$

其中使用混合偏导数相等。转置由满秩而单射，故 $\dot \xi=0$，证得浸入。一方面 $i_S^*\alpha=0$，另一方面因而也有 $i_S^*d\alpha=0$；在接触超平面的辛形式 $d\alpha$ 下，这个 $n$ 维切空间是 Lagrangian。所以浸入是 Legendrian 的；结论没有保证它全局单射。

## 33.2 底图退化可以和浸入本身正常同时发生

在一个纤维临界点处，若 $S_{\xi\xi}$ 可逆，隐函数定理给 $\xi=\xi(q)$ 的局部分支。写 $f(q)=S(q,\xi(q))$，则

$$
df=\partial_qS+\partial_\xi S\,d\xi=\partial_qS,
$$

从而该支就是 $j^1f$。如果纤维 Hessian 奇异，$\Sigma_S\to Q$ 的微分有非零核：核中的方向恰是满足 $S_{\xi\xi}\dot\xi=0$ 的 $(0,\dot\xi)$。前沿投影 $(q,p,z)\mapsto(q,z)$ 对这些方向也失秩，因为在 $\Sigma_S$ 上 $dz=p\,dq$。不过定理 33.1 的满秩条件允许 $S_{q\xi}$ 在这些方向上非零，故完整的 Legendrian 浸入仍可光滑。

例如在 $Q=\mathbb R$ 取

$$
S(q,\xi)=\xi^3/3-q\xi .
$$

零集是 $q=\xi^2$，且 $\partial_q(\partial_\xi S)=-1$，符合生成族条件。按 $\xi$ 参数读得

$$
(q,p,z)=(\xi^2,-\xi,-2\xi^3/3).
$$

前沿 $(q,z)$ 的像满足 $z^2=(4/9)q^3$、$q\ge0$，在原点形成半三次尖点；而 $p=-\xi$ 的导数处处为 $-1$，完整提升在原点没有失去浸入性。对于 $q>0$ 有两个局部高度分支，在 $q=0$ 恰好无法把 $\xi$ 继续当作 $q$ 的光滑函数。

## 33.3 哪些改写只改变辅助变量，不改变 Legendrian

若按底点用纤维微分同胚 $\xi=\Psi(q,\eta)$ 重参数，令 $\widetilde S(q,\eta)=S(q,\Psi(q,\eta))$，则

$$
\partial_\eta\widetilde S=(D_\eta\Psi)^{\mathsf T}\partial_\xi S,\qquad
\partial_q\widetilde S=\partial_qS+\partial_\xi S\,D_q\Psi .
$$

第一式将临界集一一对应，并使满秩条件保持；在第二式右边的附加项在临界集上消失。因此改写不改变 $(q,p,z)$ 的像。若再加一个与旧变量独立、临界值为零的非退化二次型 $B(\zeta)$，新的纤维变量必须有 $\zeta=0$，所得 Legendrian 也不变。这称为稳定化。两种改写都改变生成族的书写，却没有给原来的 Legendrian 添分支。下一章用两份生成族相减来检测 Reeb 弦，并分开看到几何与辅助变量怎样分别进入 Morse 指标。

## 习题

[查看本章题解](SOLUTIONS.md#第三十三章)

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 对 $S(q,\xi)=g(q)+h(q)\xi+\xi^2/2$，求纤维临界点、生成的底函数及对应的一阶喷流。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 对 $S(q,\xi)=q\xi$，整个纤维 Hessian 为零。验证生成族的满秩条件，写出所得 Legendrian 并说明底图失去了多少维。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 对 $S(q,\xi)=\xi^4/4+q\xi$，给出前沿及其提升的参数式。前沿在原点失秩时，提升为什么仍为浸入？

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 取 $S(q,\xi)=\xi^4/4-q\xi^2/2$。解释为什么不能在 $(q,\xi)=(0,0)$ 引用定理 33.1；写出纤维临界集的各支并说明它在原点有什么问题。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 将尖点例改写成 $\widetilde S(q,\eta)=S(q,\eta+q)$。直接求临界方程，核对在临界集上的 $p,z$ 读数与原例一致。

</div>
