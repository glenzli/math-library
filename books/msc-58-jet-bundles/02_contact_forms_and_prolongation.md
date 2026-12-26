# 用接触形式找回真正的截面

如果一个表在每点都列出 $u$ 与 $u_x$，它只是给出了 $J^1E$ 的一个截面。把数值 $u$ 当作函数以后，它的导数还需要与表中列出的 $u_x$ 相等。例如在实直线丛上，表 $(x,0,1)$ 每点都有一个局部射流实现，但这整张表不能是同一个函数的一阶射流。一组一阶微分形式可以直接测出这种差异。

## 识别完整截面

**定义 2.1（接触形式）。** 设 $r\ge 1$。第一章中的多重指标加 $e_i$ 表示在第 $i$ 个位置加一。在 $J^rE$ 的适配射流坐标 $(x^i,u^\alpha_I)$ 中，定义接触一形式

$$
  \theta^\alpha_I=du^\alpha_I-\sum_{i=1}^n u^\alpha_{I+e_i}\,dx^i,
  \qquad |I|<r .
$$

式中的坐标 $u^\alpha_I$ 是未除以 $I!$ 的实际偏导数值。接触形式在 $J^rE$ 上只定义到 $|I|<r$，因为最高阶导数的变化需要更高一阶的坐标。若 $\sigma$ 是 $J^rE\to M$ 的光滑局部截面，并且在其定义域内等于某个截面的延长 $j^r s:x\mapsto j^r_x s$，便称 $\sigma$ 为完整截面（holonomic section）。

**命题 2.2（接触判据）。** 对 $J^rE\to M$ 的光滑局部截面 $\sigma$，以下两件事等价。其一是 $\sigma$ 完整，其二是每个适配坐标图上的接触形式都被 $\sigma$ 拉回为零。每个图中接触形式生成的一形式子丛在重叠处一致。

**证明。** 若 $\sigma=j^r s$，由链式法则和混合偏导交换，
$d(\partial^If^\alpha)=\sum_i\partial^{I+e_i}f^\alpha\,dx^i$，故所列拉回为零。反过来，令 $s=\pi^r_0\circ\sigma$，这里 $\pi^r_0:J^rE\to E$ 取射流的值。在适配坐标中写 $f^\alpha=u^\alpha_0\circ\sigma$，并记 $p^\alpha_I=u^\alpha_I\circ\sigma$。拉回为零意味着
$\partial_{x_i}p^\alpha_I=p^\alpha_{I+e_i}$。从 $p^\alpha_0=f^\alpha$ 出发做归纳。给定任一非零指标 $J$，取一个 $J_i>0$ 的分量，从 $p^\alpha_{J-e_i}=\partial^{J-e_i}f^\alpha$ 求 $x_i$ 导数，得到 $p^\alpha_J=\partial^J f^\alpha$。故 $\sigma=j^r s$，其中 $s$ 由值坐标唯一决定。

下面核对图间的一致性。新坐标 $y^j=\phi^j(x)$，写 $v^\alpha_I=F^\alpha_I(x,(u_J)_{|J|\le |I|})$，这是命题 1.2 给出的换图函数。求微分并代入
$du^\beta_J=\theta^\beta_J+\sum_i u^\beta_{J+e_i}dx^i$，可将新接触形式写为旧接触形式的线性组合加上一项 $\sum_i b_i dx^i$。这里 $\theta^\beta_J$ 在本式中都有定义，因为 $|J|\le |I|<r$。在任一点 $\xi\in J^rE$，选择一个局部截面 $s$ 实现 $\xi=j^r_a s$。将等式用 $j^r s$ 拉回，在 $a$ 处新旧接触形式都为零，而 $(j^r s)^*dx^i=dx^i$ 仍线性独立，所以 $b_i(\xi)=0$。每个射流都能实现，因此所有 $b_i$ 都为零。对逆换图重复论证，可知两组形式张成同一个子丛。$\square$

在一维底空间和一维纤维的一阶情形，坐标为 $(x,u,p)$，$\theta=du-p\,dx$。沿表 $\sigma(x)=(x,0,1)$ 拉回得到 $-dx$，所以它未通过检验。沿表 $\sigma(x)=(x,x^2,2x)$ 拉回为 $2x\,dx-2x\,dx=0$，它正是 $u=x^2$ 的延长。

## 对微分方程求导

总导数回答的是这样的问题。给定从导数表计算的量 $F$，如果一张表来自真正的函数，这个量沿底空间的导数是什么？普通的 $\partial_{x_i}$ 假定表中其他坐标都固定，所以只对 $F$ 的显式 $x_i$ 依赖求导。沿完整截面移动时，导数坐标也在变化。

**定义 2.3（总导数）。** 设 $F$ 为 $J^rE$ 上适配图中的光滑标量函数。相对于该底坐标，$F$ 的总导数 $D_iF$ 定义在 $J^{r+1}E$ 的相应开集上，由下式给出，右端中的 $F$ 及其偏导都在截断后的 $r$ 阶射流上求值。

$$
  D_iF=\frac{\partial F}{\partial x_i}
  +\sum_{\alpha=1}^m\ \sum_{|I|\le r}
   u^\alpha_{I+e_i}\frac{\partial F}{\partial u^\alpha_I}.
$$

**命题 2.4（链式法则与交换）。** 每个光滑局部截面 $s$ 都满足
$(D_iF)\circ j^{r+1}s=\partial_{x_i}(F\circ j^r s)$。对固定底坐标，$D_iD_jF=D_jD_iF$，等式在 $J^{r+2}E$ 的相应开集上成立。

**证明。** 沿 $j^r s$ 求普通偏导，变量 $u^\alpha_I$ 变成函数 $\partial^If^\alpha$，其 $x_i$ 导数为 $\partial^{I+e_i}f^\alpha$。代回通常链式法则便得到第一式。再对一阶总导数施用第一式，两个复合式沿任一 $j^{r+2}s$ 分别是普通混合偏导 $\partial_{x_i}\partial_{x_j}(F\circ j^r s)$ 与反序。两者相等。任一点的 $(r+2)$ 阶射流都由一个局部截面实现，故相等不限于某个选定的截面。$\square$

**例 2.5（延拓到下一阶）。** 若标量方程是 $F(j^r_x s)=0$，任何光滑解都满足高一阶条件

$$
  F\circ\pi^{r+1}_r=0,\qquad D_iF=0\quad(1\le i\le n)
$$

沿其 $(r+1)$ 阶射流成立。这是因为对解上的恒等式求导，命题 2.4 给出等号左侧。以二维调和方程为例，令 $F=u_{xx}+u_{yy}$，则延拓中必须有

$$
  u_{xx}+u_{yy}=0,\qquad
  u_{xxx}+u_{xyy}=0,\qquad
  u_{xxy}+u_{yyy}=0.
$$

设在一个三阶导数表中，所有二阶条目为零，只有 $u_{xxx}=1$ 的三阶条目非零。它依命题 1.2 可以由光滑函数在该点实现，也满足原来的二阶方程。第一个三阶条件却不成立，因此没有邻域上的调和解在该点具有这张表。

设 $p,q$ 是开矩形上的光滑实值函数。另一个相容性问题来自 $u_x=p(x,y)$、$u_y=q(x,y)$。任何光滑解都要求 $p_y=q_x$，而在这个开矩形上该条件也足够。选矩形内基点 $(a,b)$，对任意常数 $c$ 定义

$$
 u(x,y)=c+\int_a^x p(s,b)\,ds+\int_b^y q(x,t)\,dt .
$$

求 $y$ 导数给 $q(x,y)$，求 $x$ 导数给
$p(x,b)+\int_b^y q_x(x,t)\,dt=p(x,y)$，其中最后一步用 $q_x=p_y$。例如 $p=y,q=x$ 给出 $u=xy$ 加一个常数。若改为 $p=0,q=x$，则 $p_y=0$ 与 $q_x=1$ 矛盾，即使每一点的两个一阶数值都允许单独指定。

**延伸阅读。** 有限阶接触判据和总导数的链式法则已经在本章给出。一般偏微分方程的形式可积性以及无限阶射流上的变分双复形，分别需要进一步研究延拓映射和微分形式的结构。Anderson 讲义第 1 章第 14 页给出了无限阶接触形式以及它们在哪一个有限阶射流丛上已有定义。[Anderson，《The Variational Bicomplex》第 1 章](https://ncatlab.org/nlab/files/AndersonVariationalBicomplex.pdf#page=43)

## 练习

<div data-mb-exercise="jet02-contact-values">

**2.1。** 在平凡直线丛的二阶射流图中，判断 $\sigma(x)=(x,\sin x,\cos x,-\sin x)$ 是否完整。若将最后一个条目改成零，求两个接触形式各自的拉回，并说明它能否在非空开区间上仍然完整。

</div>

<div data-mb-exercise="jet02-contact-change">

**2.2。** 对一阶射流的换图 $y=2x$、$v=e^u$，算出 $v_y$。证明 $dv-v_y\,dy=e^u(du-u_x\,dx)$，说明两个坐标中拉回为零的要求等价。

</div>

<div data-mb-exercise="jet02-total-product">

**2.3。** 在平凡实直线丛上令 $F(x,u,p)=xp^2+u$，其中 $p=u_x$。在二阶坐标 $(x,u,p,q)$ 中求 $DF$，然后在截面 $u=x^2$ 上核对命题 2.4 的两边。

</div>

<div data-mb-exercise="jet02-prolonged-product">

**2.4。** 两个底变量为 $x,y$，令 $F=u_xu_y-x$。写出 $D_xF$、$D_yF$。在原点给出一个满足 $F=0$，但不能由邻域上的方程解实现的二阶射流，并解释原因。

</div>

<div data-mb-exercise="jet02-gradient-compatibility">

**2.5。** 在包含原点的开矩形上先取 $p=y+2x$、$q=x-y$。用相容条件和积分公式求满足 $u_x=p$、$u_y=q$、$u(0,0)=1$ 的唯一解。若改用 $q=x-y+x^2$，说明为什么原点周围不存在解，尽管 $p_y=q_x$ 在原点成立。

</div>
