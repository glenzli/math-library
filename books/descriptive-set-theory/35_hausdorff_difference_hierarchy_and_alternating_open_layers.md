# 第三十五章　开集的交替差，怎样排成一列可数的层

开集只需一次划入；局部闭集往往需要先切掉一片开区，再把余下的一片开区划入。沿这个想法继续，可以指定一列递增开集，按每个点首次被覆盖的轮次来判定颜色。上一章的对称导数可以判断两色能否分离，却未说明给定轮数够不够。本章用一个每轮只删指定颜色的导数给出精确判据，并由此得到 Hausdorff 差层级定理。

## 35.1 一点只看它第一次出现的层

任一序数 $\xi$ 都可唯一写为 $\lambda+n$，其中 $\lambda$ 是零或极限序数，$n$ 是非负整数。记 $\pi(\xi)=n\bmod2$；这是看序数末端的有限部分，而不是试图给无穷集合数出奇偶。比如 $\pi(\omega)=0$、$\pi(\omega+1)=1$。

固定非零可数序数 $\alpha$。给定递增开集族 $(U_\xi)_{\xi<\alpha}$，定义
$$
 D_\alpha(U)
 =\bigcup_{\substack{\xi<\alpha\\\pi(\xi)\ne\pi(\alpha)}}
      \left(U_\xi\setminus\bigcup_{\eta<\xi}U_\eta\right).
 \tag{35.1}
$$
这说明同一个点至多由一层决定；从未覆盖的点不属于结果。记 $\mathsf D_\alpha(X)$ 为所有这种形式的集合。比如 $\mathsf D_1(X)$ 是所有开集，$\mathsf D_2(X)$ 的集合形如 $U_1\setminus U_0$，其中 $U_0\subseteq U_1$ 都开。每个差层都是局部闭集；补集由未选择的差层和最后仍未覆盖的闭集组成。因此对度量空间，有 $\mathsf D_\alpha(X)\subseteq\Delta^0_2(X)$。

若 $0<\alpha<\beta$，则 $\mathsf D_\alpha(X)\subseteq\mathsf D_\beta(X)$。具体地，若目标奇偶相同，就令 $j(\xi)=\xi$；若不同，就令 $j(\xi)=\xi+1$。两种情况下 $j$ 都严格递增，并且 $j(\xi)<\beta$ 对每个 $\xi<\alpha$ 成立。定义 $V_\eta=\bigcup_{j(\xi)\le\eta}U_\xi$（$\eta<\beta$，并集的指标为 $\xi<\alpha$）。原先第一次在第 $\xi$ 层出现的点，现在第一次在第 $j(\xi)$ 层出现；两边颜色判定相同。原先未出现的点仍未出现。\n\n## 35.2 要测指定层数，必须先固定目标奇偶

给定 $A\subseteq X$，令 $A^1=A$、$A^0=X\setminus A$。对一个固定的目标奇偶 $p\in\{0,1\}$，令
$$
 c_\xi^p=\mathbf 1_{\{\pi(\xi)\ne p\}},\qquad
 T_0^p=X,\qquad
 T_{\xi+1}^p=\overline{T_\xi^p\cap A^{\,1-c_\xi^p}},
 \qquad T_\lambda^p=\bigcap_{\xi<\lambda}T_\xi^p.
 \tag{35.2}
$$
末式只用于非零极限序数。取闭包时只用当前余集 $T_\xi^p$ 中颜色与 $c_\xi^p$ 相反的点；于是从当前层删掉的是整个相对开区中可以确证为 $c_\xi^p$ 的点。换目标奇偶 $p$ 会换掉每一轮许可删去的颜色，所以记号必须保留这个上标。闭包仍取在 $X$ 中，全部 $T_\xi^p$ 都闭且递减。

**定理 35.1（精确差层判据）。** 对所给的 $\alpha$，取 $p=\pi(\alpha)$。则
$$
 A\in\mathsf D_\alpha(X)\quad\Longleftrightarrow\quad T_\alpha^p\cap A=\varnothing .
 \tag{35.3}
$$

**证明。** 若 $A=D_\alpha(U)$，记 $E_\xi=X\setminus\bigcup_{\eta<\xi}U_\eta$，直到 $\xi=\alpha$。在 $E_\xi$ 内，开集 $U_\xi$ 首次覆盖的点必具有颜色 $c_\xi^p$，所以 $E_\xi\cap A^{1-c_\xi^p}\subseteq E_{\xi+1}$。用归纳证明 $T_\xi^p\subseteq E_\xi$：在后继步由 $E_{\xi+1}$ 闭，(35.2) 取闭包后仍在其中；极限步取交即可。最后 $E_\alpha$ 未被任何开集覆盖，全部不在 $A$，故 $T_\alpha^p\cap A=\varnothing$。

反之令 $U_\xi=X\setminus T_{\xi+1}^p$。这些开集递增，且 $\bigcup_{\eta<\xi}U_\eta=X\setminus T_\xi^p$：对后继有最大的一项，对极限用 (35.2)，零步为空并。因此首次进入 $U_\xi$ 的点正是 $T_\xi^p\setminus T_{\xi+1}^p$，它们全部属于 $A^{c_\xi^p}$。未被任何 $U_\xi$ 覆盖的点位于 $T_\alpha^p$，按假设不在 $A$。所以 (35.1) 选出的恰是 $A$。$\square$

例如 $\alpha=1$ 时 $p=1$，先删 $A$ 的内部，新余集为 $\overline{X\setminus A}$，判据恰说 $A$ 是开集。$\alpha=2$ 时 $p=0$，先留 $\overline A$，再留 $\overline{\overline A\setminus A}$。其与 $A$ 不交，恰说 $A$ 在 $\overline A$ 中相对开，这与「局部闭」一致。

## 35.3 对称导数给出一个上界，不必猜到最短形式

**定理 35.2（Hausdorff 差层级）。** 对 Polish 空间 $X$，有
$$
 \Delta^0_2(X)=\bigcup_{0<\alpha<\omega_1}\mathsf D_\alpha(X).
 \tag{35.4}
$$
若上一章对 $A,X\setminus A$ 运行的对称导数在 $\delta>0$ 变空，则可取 $\alpha=2\cdot\delta$。这里 $2$ 在序数乘法左侧，按先后排列 $\delta$ 组各两步的轮次。

**证明。** 一边已由局部闭差层得到。反过来，若 $A\in\Delta^0_2(X)$，由定理 34.2，取可数 $\delta$ 使对称余层 $F_\delta=\varnothing$。若 $X$ 为空，可直接取 $\alpha=1$，其开集也为空。以下可取 $\delta>0$。序数乘积 $2\cdot\delta$ 的位置按对分成 $2\cdot\xi,2\cdot\xi+1$（$\xi<\delta$），前者总为偶，后者为奇。确实，若 $\xi=\lambda+n$，则 $2\cdot\xi=2\cdot\lambda+2n$，其中 $2\cdot\lambda$ 为零或极限；当 $\lambda$ 是极限时这是因为乘积在右侧极限处取严格递增并的上确界。因此目标 $2\cdot\delta$ 为偶，(35.2) 先删颜色 $0$，后删颜色 $1$。

从任一闭余集 $F$ 开始，这两步得到 $\overline{\overline{F\cap A}\setminus A}$，它包含于 $\overline{F\cap A}\cap\overline{F\setminus A}$：取第二次闭包的集合既在闭集 $\overline{F\cap A}$ 内，又在 $F\setminus A$ 内。用导数的单调性归纳得 $T^0_{2\cdot\xi}\subseteq F_\xi$；极限阶段的 $2\cdot\eta$（$\eta<\xi$）在 $2\cdot\xi$ 下共尾，所以包含关系可通过取交延续。于是 $T^0_{2\cdot\delta}=\varnothing$，用 (35.3) 即可。$\square$

也可反向估计：若已有一个长度为 $\alpha$ 的差层表示，定理 35.1 中的 $E_\xi$ 满足 $F_\xi\subseteq E_\xi$，其中 $F_\xi$ 指对称余层。因为 $U_\xi\cap E_\xi$ 当轮只含一种颜色，其开邻域会使该部分从对称导数中消失；后继步保持包含，极限步同时取交。故 $F_\alpha\subseteq E_\alpha\subseteq X\setminus A$，所以 $F_{\alpha+1}=\varnothing$。这给上下两个轮数界，但不把它们误当成完全相同的秩。

## 习题

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 写出 $D_1(U),D_2(U),D_3(U)$ 各自的展开式。对递增开集 $U_0=(0,1)$、$U_1=(0,2)$、$U_2=(0,3)$，分别计算三个集合，前两次只取相应的初段。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 给定一个长度为 $\alpha$ 的开集族，最后追加 $U_\alpha=X$。证明这样得到的长度 $\alpha+1$ 的差层表示给出的正是原集合的补集，明确从未被原族覆盖的点落在哪一层。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 计算 $2\cdot(\omega+2)$ 与 $(\omega+2)\cdot2$。若对称余层在 $\delta=\omega+2$ 变空，写出定理 35.2 的构造中与最后两轮 $\xi=\omega,\omega+1$ 对应的四个位置及各自许可删去的颜色。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 取平面子空间 $X=\{o\}\cup\{x_n:n\ge1\}\cup\{y_{n,m}:n,m\ge1\}$，其中 $o=(0,0)$、$x_n=(1/n,0)$、$y_{n,m}=(1/n,1/(nm))$。令 $A=\{x_n:n\ge1\}$。给出 $A$ 的长度二差层表示，并计算对称余层，说明反向界 $\alpha+1$ 在这里取到。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 证明连续原像不增加差层表示的长度。然后在 $\mathbb R$ 中给一个在第二轮删空、却不在 $\mathsf D_1(\mathbb R)$ 的集合，说明仅有对称删空的轮数不足以代替 (35.3)。

</div>

[查看本章题解](SOLUTIONS.md#第三十五章)
