# 第六章　每步精确保能量，为什么仍可能不辛

给摆做数值积分，辛方法可以让能量误差长期在小范围内波动，却通常不会让每一步的能量原封不动。能不能反过来，把“这一步走完能量不变”直接写进更新式？可以：不看某一点的切向梯度，而看沿这一步线段积累的能量差。代价不是必然低阶，而是即使时间反演和能量都保住了，相空间的面积仍可能改变。

## 6.1 把梯度换成一条割线上的平均

取正则坐标 $z=(q,p)\in U\subseteq\mathbb R^{2d}$，$U$ 开，$H:U\to\mathbb R$ 为能量函数。取
$$
J=\begin{pmatrix}0&\operatorname{Id}\\-\operatorname{Id}&0\end{pmatrix},
\qquad \dot z=J\nabla H(z).
$$
考虑端点 $x,y\in U$ 且整条连线 $[x,y]\subset U$。一个**离散梯度**是满足
$$
H(y)-H(x)=\overline\nabla H(x,y)\cdot(y-x),\qquad
\overline\nabla H(x,x)=\nabla H(x)
$$
的向量函数。这样定义只约束了沿位移方向的分量，未必唯一。自然的一种选择是**平均向量场法所用的离散梯度**
$$
\overline\nabla H(x,y)=\int_0^1\nabla H((1-s)x+s y)\,ds.
$$
两条条件都由微积分基本定理或代入对角线得到。换元 $s\mapsto1-s$ 还说明，这个离散梯度对交换 $x,y$ 不变。一步更新定义为求 $y$ 使
$$
y=x+hJ\overline\nabla H(x,y).
$$
如果线段留在 $U$ 内且确实解出了这个隐式方程，则
$$
H(y)-H(x)=h\,\overline\nabla H(x,y)^{\mathsf T}J\overline\nabla H(x,y)=0.
$$
最后一步只用了 $J$ 斜对称，甚至不需要这个梯度一定是上面那个积分。但这段代数代入没有证明隐式方程有解，也没有为多个解规定该走哪一支。

## 6.2 小步解唯一，且没有为保能量丢掉二阶

**定理 6.1（平均向量场法的局部解和阶）。** 设 $H\in C^3(U)$。在任意紧集 $K\subset U$ 上，对所有充分小的正负 $h$，平均向量场步有唯一靠近 $x\in K$ 的解 $y$，且 $y-x=O(h)$ 一致成立。取这条小步分支，更新精确保持 $H$，满足时间反演，且一步点误差为 $O(h^3)$。若精确轨道在固定时间段内紧含于 $U$，该分支以固定正步长迭代的全局点误差为 $O(h^2)$。

**证明。** 选一个统一半径 $r>0$，使以 $x\in K$ 为心、半径 $2r$ 的闭球均留在一个紧含于 $U$ 的集合内。记其上 $\|\nabla H\|$ 与 $\|D^2H\|$ 的共同上界分别为 $G,L$。对固定 $x$，右端映射
$$
T_x(y)=x+hJ\int_0^1\nabla H((1-s)x+sy)\,ds
$$
在闭球 $\|y-x\|\le r$ 上满足 $\|T_x(y)-x\|\le |h|\|J\|G$，且
$$
\|T_x(y)-T_x(\widetilde y)\|
\le |h|\|J\|L\int_0^1s\,ds\ \|y-\widetilde y\|
=\frac{|h|\|J\|L}{2}\|y-\widetilde y\|.
$$
取 $|h|$ 足够小，就能把闭球映到自身、并使 Lipschitz 常数小于 $1$。压缩映射给出唯一局部解，且 $\|y-x\|\le |h|\|J\|G$。把初值集略增大后可用同一构造；由于梯度平均对称，交换两端并将 $h$ 换为 $-h$ 后原式仍成立，且两端彼此都在局部唯一球内。这给出该分支的时间反演。能量恒等式已在上节证明。

令 $F=J\nabla H$、$\Delta=y-x$。用 Taylor 公式沿线段积分，
$$
\overline\nabla H(x,y)
=\nabla H(x)+\tfrac12 D^2H(x)\Delta+O(\|\Delta\|^2).
$$
由 $\Delta=O(h)$ 先得 $\Delta=hF(x)+O(h^2)$，将这个式子代回线性项即得
$$
\Delta=hF(x)+\frac{h^2}{2}DF(x)F(x)+O(h^3).
$$
与真流在同一紧集上的二阶 Taylor 公式比较，得到一致一步误差 $O(h^3)$。对于固定时间全局界，在真轨道周围取紧邻域，逐步用精确流的 Lipschitz 界和这个一致缺陷相加，得到 $e_{n+1}\le e^{L_0 h}e_n+C h^3$；与推论 5.3 同样的归纳给出 $e_n\le C_T h^2$ 并保证各步留在邻域中。

## 6.3 二次能量给的是中点法

**命题 6.2（二次 Hamilton 量时两种结构都保住）。** 若 $H(x)=x^{\mathsf T}Kx/2+b^{\mathsf T}x+c$，其中 $K$ 实对称，则平均向量场步就是隐式中点法，且在其线性方程可逆时为辛映射。

**证明。** 梯度 $Kx+b$ 为仿射函数，故其线段平均等于在中点的值。令 $A=JK,\Omega=J^{-1}$，该步的初值导数矩阵为
$$
M=(\operatorname{Id}-hA/2)^{-1}(\operatorname{Id}+hA/2).
$$
由 $A^{\mathsf T}\Omega+\Omega A=0$，
$$
(\operatorname{Id}+hA/2)^{\mathsf T}\Omega(\operatorname{Id}+hA/2)
=(\operatorname{Id}-hA/2)^{\mathsf T}\Omega(\operatorname{Id}-hA/2).
$$
左右的两个线性因子互相交换，因为都是 $A$ 的多项式。用 $\operatorname{Id}-hA/2$ 的逆在两侧解出 $M^{\mathsf T}\Omega M=\Omega$，即辛性。常数和仿射平移部分不改变初值导数。保能量仍由第一节的通用恒等式给出。

## 6.4 一个精确保能量却缩小局部面积的步

**例题 6.3（四次振子）。** 在一对正则坐标中取 $H(q,p)=p^2/2+q^4/4$，将一步后的坐标记为 $(Q,P)$。公式化为
$$
Q-q=\frac h2(p+P),\qquad
P-p=-h\,A(q,Q),\qquad
A(q,Q)=\frac{q^3+q^2Q+qQ^2+Q^3}{4}.
$$
它精确保持这个四次能量。为检验辛性，分别对初始变量与终点变量微分：
$$
\begin{pmatrix}1&-h/2\\hA_Q&1\end{pmatrix}
\begin{pmatrix}dQ\\dP\end{pmatrix}
=\begin{pmatrix}1&h/2\\-hA_q&1\end{pmatrix}
\begin{pmatrix}dq\\dp\end{pmatrix}.
$$
对于小步分支，左侧系数矩阵可逆（在 $h=0$ 时就是恒等矩阵）。从而
$$
\det D(Q,P)=\frac{1+(h^2/2)A_q}{1+(h^2/2)A_Q}.
$$
在初值 $(q,p)=(0,1)$ 处，$Q=h+O(h^2)$，所以对充分小的 $h>0$ 有 $Q\ne0$。这时 $A_q=Q^2/4$、$A_Q=3Q^2/4$，故行列式严格小于 $1$。在二维，相空间辛形式是面积形式，保持它要求该行列式等于 $1$。因此这个精确保能量、时间可逆的更新却不是辛映射；“可逆”允许反步将缩小的面积再放回去，不要求每一步自身保持面积。

上一章的回文组合提高了阶且保留辛性，这一章的更新保留的是原能量。选哪个方法，要先问任务最在意的是精确的能量账、相空间的几何，还是固定时间内的轨迹误差，而不是把“更保结构”当成一个只有单一方向的指标。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1（中点法也会累积相位误差）。** 对 $H=(p^2+\omega^2q^2)/2$、$\omega>0$，在坐标 $(\omega q,p)$ 中写出平均向量场步的矩阵，求 $h>0$ 时的转角。将它展开到 $h^3$，比较原周期与数值周期，并说明为什么保能量并不能消掉相位误差。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2（另一个能精确保住的量）。** 设 $\ell$ 为常向量，且 $\ell^{\mathsf T}J\nabla H(z)=0$ 对整个定义域成立。证明平均向量场步精确保持 $\ell^{\mathsf T}z$。例如两个一维粒子以势能 $V(q_1-q_2)$ 相互作用、动能是 $p_1^2/(2m_1)+p_2^2/(2m_2)$，其中 $m_i>0$，写出由此守住的线性量并验证前提。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3（对整个相平面都辛，势能能有多复杂）。** 取 $H(q,p)=p^2/2+V(q)$，$V\in C^3(\mathbb R)$。证明若平均向量场步在每个状态处对所有充分小的正步长都辛，则 $V$ 必为次数至多二的多项式。提示：用 $A(q,Q)=\int_0^1 V'((1-s)q+sQ)\,ds$ 推导例题 6.3 的行列式公式，比较 $A_Q-A_q$ 在 $Q-q$ 小时的首项。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4（小步分支和远处的代数解）。** 对练习 6.3 的 $H$，证明若 $V$ 处处凸，则对任意起点和任意固定的实 $h\ne0$，平均向量场方程有唯一解。在 $V(q)=-q^4/4$、$(q,p)=(0,0)$ 时写出任意 $h>0$ 的所有解，找出局部方法应取哪一个。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5（迭代残差如何变成能量差）。** 若某个计算点对满足 $y-x=hJ G_{\rm num}+r$，其中 $G_{\rm num}$ 是精确平均梯度 $\overline\nabla H(x,y)$ 的近似，且 $\|G_{\rm num}-\overline\nabla H(x,y)\|\le\varepsilon$，证明只要该段上 $\|\nabla H\|\le G$，就有
$$
|H(y)-H(x)|\le G\bigl(\|r\|+|h|\|J\|\varepsilon\bigr).
$$
给出固定时段 $nh\le T$（$h>0$）上统一残差、积分误差的累计界，并讨论何时仅有精确的梯度积分却仍不能宣布保能量。

</div>
