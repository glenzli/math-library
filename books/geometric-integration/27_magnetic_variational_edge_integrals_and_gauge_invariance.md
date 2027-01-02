# 第二十七章　磁 Lagrange 函数的边积分与规范不变性

离散变分原理里，一步由两个端点决定，常见的做法是用边的中点近似被积函数。但磁势不是唯一的：给它加上一个函数的全微分，不会改变连续运动。如果把磁势只在中点取一次，离散轨道可能反而分辨出了本来不能分辨的两套磁势。本章保留磁项的整条边积分，再从端点变分里读出只依赖磁场的运动规律与辛形式。

## 27.1 规范变换下的边积分与端点差

取开集 $U\subset\mathbb R^d$ 内的坐标，质量归一为一，设光滑磁势一形式为 $\alpha$、势能为 $V$。连续拉格朗日量是
$$
L(q,v)=\tfrac12|v|^2+\alpha_q(v)-V(q),\qquad \beta=d\alpha.
$$
为避免跨出坐标区域，以下只考虑整条直边 $[q,Q]\subset U$。按[离散变分原理](07_discrete_variational_integrators_and_momentum.md)取一步的生成函数
$$
L_h(q,Q)=\frac{|Q-q|^2}{2h}
 +\int_{[q,Q]}\alpha-\frac h2\bigl(V(q)+V(Q)\bigr),\qquad h\ne0.
\tag{27.1}
$$
把磁势改为 $\alpha+d\chi$ 时，第二项正好多出 $\chi(Q)-\chi(q)$。沿离散路径求和只改首尾两项，所以固定初末位置的变分方程完全不变。这是精确的规范不变性，并不要求步长很小。

相比之下，把磁项近似成 $\alpha_{(q+Q)/2}(Q-q)$，通常不再有同样的性质。在一维、$V=0$、原磁势为零的例子，取 $\chi(q)=q^4$。记 $m=(q+Q)/2$、$\Delta=Q-q$，中点对 $d\chi$ 的估值为 $4m^3\Delta$，比精确端点差少 $m\Delta^3$。在等步长轨迹 $(-h,0,h)$ 的中间点变分，两条边的这个差各贡献 $h^3$，而动能两项互相抵消。因此，中点模型给出非零残差 $2h^3$，即使真正的磁场 $d(d\chi)$ 始终为零。

## 27.2 离散方程中的磁场与物理动量

记 $p=-D_1L_h(q,Q)$、$P=D_2L_h(q,Q)$ 为正则动量，定义物理动量为
$$
\pi=p-\alpha_q,\qquad \Pi=P-\alpha_Q.
$$
把一形式与向量用欧氏内积识别。设 $r(s)=q+s\Delta$。若端点变分为 $(u,w)$，则路径上的位移为 $\eta(s)=(1-s)u+sw$。对边积分求一次变分并分部积分，得
$$
\delta\int_{[q,Q]}\alpha
=\alpha_Q(w)-\alpha_q(u)+\int_0^1\beta_{r(s)}(\eta(s),\Delta)\,ds .
\tag{27.2}
$$
具体来说，微分被积函数给 $(D\alpha\,\eta)\cdot\Delta+\alpha(\dot\eta)$，后项积分一次得到端点，再减去 $(D\alpha\,\Delta)\cdot\eta$，二者之差恰为 $d\alpha(\eta,\Delta)$。因而物理端点公式为
$$
\begin{aligned}
\pi&=\frac\Delta h +\frac h2\nabla V(q)
      -\int_0^1(1-s)\,\beta_{r(s)}(\,\cdot\,,\Delta)\,ds,\\
\Pi&=\frac\Delta h -\frac h2\nabla V(Q)
      +\int_0^1s\,\beta_{r(s)}(\,\cdot\,,\Delta)\,ds.
\end{aligned}
\tag{27.3}
$$
这里 $\beta(\,\cdot\,,\Delta)$ 是一形式，仍用欧氏内积认成向量。除了坐标选取，(27.3) 完全没有使用 $\alpha$ 的具体规范。

## 27.3 磁辛形式的保持与二阶精度

对一步生成函数有 $dL_h=-p\cdot dq+P\cdot dQ$。再取一次外微分，得正则相空间的 $\omega_0=\sum_i dq_i\wedge dp_i$ 在一步前后相同。在物理坐标 $p=\pi+\alpha_q$ 中，拉回后保的是
$$
\omega_\beta=\sum_i dq_i\wedge d\pi_i-\beta .
\tag{27.4}
$$
负号来自 $\sum_i dq_i\wedge d\alpha_i=-d(\sum_i\alpha_i\,dq_i)$；不能只把 $p$ 换成 $\pi$ 却仍宣称保持原来的正则形式。规范改动正则动量与磁势的增量相同，因而物理动量与 $\omega_\beta$ 都不变。

局部求解时令 $w=\Delta/h$。第一行 (27.3) 形式为 $\pi=w+h R(q,w,h)$，故在 $h=0$ 处对 $w$ 的导数为恒等，可用隐函数定理得到随步长平滑的本地分支。两行相减给出一致性：
$$
\dot q=\pi,\qquad
\dot\pi=\beta_q(\,\cdot\,,\pi)-\nabla V(q).
$$
此外 $L_{-h}(Q,q)=-L_h(q,Q)$，所以本地一步 $\Phi_h$ 满足 $\Phi_{-h}=\Phi_h^{-1}$。若展开 $\Phi_h(y)=y+h f(y)+h^2g(y)+O(h^3)$，这个对称式给 $2g=Df\,f$，恰是精确流的二阶项。因此在固定紧范围与充分小步长下，这个对称变分步是二阶法。这里的对称性是反步恢复原状态，不是说固定磁场下单独把速度取反就一定给物理时间反演。

## 习题

[查看本章题解](SOLUTIONS.md#第二十七章)

<div data-mb-exercise="ch27-ex01">

**练习 27.1。** 当 $\alpha$ 为常系数一形式、$V=0$ 时，直接求两边的正则动量和物理动量，证明一步就是直线匀速运动。

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2。** 独立算出 $\chi(q)=q^4$ 的中点磁项与端点差，逐项对两条边的公共端点求导，验证 $(-h,0,h)$ 的变分残差为 $2h^3$。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3。** 由 $p=\pi+\alpha_q$ 展开 $\sum_i dq_i\wedge dp_i$，核查 (27.4) 的符号。若 $\pi$ 误被当作正则动量，遗漏的项是什么？

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4。** 从 (27.3) 相减得到一步的物理动量增量。对小 $h$ 取一阶项，说明端点磁场的两种权重为什么合为无权边积分。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5。** 从生成函数的反向等式 $L_{-h}(Q,q)=-L_h(q,Q)$ 推导反步时的两端动量。在 Taylor 展开里直接验证对称性迫使二阶项等于精确流的二阶项。

</div>
