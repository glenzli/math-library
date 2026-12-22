# 第二章　余切坐标中的 Hamilton 方程

同一条运动可以用不同的尺读出来。例如，只在 $x>0$ 的一段轨迹上，把位置从 $x$ 改记为 $q=\log x$，那么速度变成 $\dot q=\dot x/x$。但动量能不能也照这个比例改？如果用新坐标写一套方程，再换回原坐标，必须得到原来的运动，这给了我们一个直接的核验办法。本章先找出动量的换算规则，再说明为什么这一规则决定了 Hamilton 方程的形状，也为下一章从对称性读出守恒量做准备。

先修：多元微积分、逆函数定理、常微分方程局部解及其对初值的光滑依赖。本章先在坐标区域中推导，不需要预先知道一般辛流形的定理。

## 2.1 与速度配对的动量

**定义 2.1（余切坐标与标准一形式）。** 设 $U\subset\mathbb R^d$ 为非空开集，$d\ge1$。构形是点 $q\in U$，速度是该点的切向量 $v\in\mathbb R^d$。余切向量 $p$ 是给速度读出线性标量 $p^\top v$ 的线性函数，用列向量 $p=(p_1,\ldots,p_d)^\top$ 记。各点的余切空间合在一起称为余切丛，在这组坐标中写为 $T^*U=U\times\mathbb R^d$。对相空间切向量 $(a,b)$，标准一形式 $\vartheta$ 给出读数 $\vartheta_{(q,p)}(a,b)=p^\top a$，即
$$
\vartheta=\sum_{i=1}^d p_i\,dq^i,\qquad
\omega=-d\vartheta=\sum_{i=1}^d dq^i\wedge dp_i .
$$
这里的二形式可以直接读成 $\omega((a,b),(c,e))=a^\top e-c^\top b$。

这个二形式是闭的，因为坐标系下系数为常数。它还是不退化的：若 $\omega((a,b),(c,e))=0$ 对所有 $(c,e)$ 成立，先取 $c=0$、任取 $e$，得 $a=0$；再取 $e=0$、任取 $c$，得 $b=0$。这里说的「辛形式」就是一个闭且不退化的交错二形式。

**命题 2.2（构形换坐标，余切动量反向变换）。** 设 $Q=\psi(q)$ 是两个开坐标区域之间的光滑微分同胚。令 $P$ 为同一个余切向量在新坐标中的分量，则
$$
P=D\psi(q)^{-\top}p,\qquad
P^\top dQ=p^\top dq.
$$
因此由 $(q,p)$ 到 $(Q,P)$ 的变换保持 $\vartheta$，也保持 $\omega$。

**证明。** 速度分量变为 $V=D\psi(q)v$。要求新旧表示对任意速度给出相同读数，就是 $P^\top D\psi(q)v=p^\top v$ 对所有 $v$ 成立。因此 $D\psi(q)^\top P=p$，可逆性给出结论。把等式逐方向读作一形式便是 $P^\top dQ=p^\top dq$。对等式取外微分并变号，由拉回与外微分交换得到二形式也不变。或者把 $d(P^\top dQ)$ 与 $d(p^\top dq)$ 逐项求导，即得同一个等式。

开头的例子现在可算：以 $x$ 的共轭动量记作 $p_x$，改用 $q=\log x$ 后，由 $p_q\,dq=p_x\,dx$ 得 $p_q=xp_x$。速度分量缩小 $x$ 倍，此处动量分量却放大 $x$ 倍。

## 2.2 用一个函数指定相空间速度

**定义 2.3（Hamilton 向量场）。** 设 $\Omega\subset T^*U$ 为开集，$H:\Omega\to\mathbb R$ 是光滑、与时间无显式关系的函数。$X_H$ 定义为使得
$$
\omega(X_H,Y)=dH(Y)
$$
对每一个相空间切向量 $Y$ 成立的向量场。本章采用 $\omega=\sum_i dq^i\wedge dp_i$ 和以上符号约定。

**命题 2.4（Hamilton 方程与能量守恒）。** 在余切坐标中，
$$
X_H=(\nabla_p H,-\nabla_q H),\qquad
\dot q=\nabla_p H,\quad \dot p=-\nabla_q H.
$$
因此 $X_H$ 存在且唯一，且任意解曲线上 $H$ 为常数。若 $Q,P$ 是命题 2.2 的新坐标，$X_H$ 在新坐标中也是由同样的方程得到，只需把 $H$ 改写成新变量的函数。

**证明。** 用 $(a,b)$ 表示待求向量，取任意 $Y=(c,e)$。比较
$$
a^\top e-c^\top b=(\nabla_q H)^\top c+(\nabla_p H)^\top e
$$
中 $c,e$ 的系数，得 $a=\nabla_p H$、$b=-\nabla_q H$。沿解曲线求导，$dH(X_H)=\omega(X_H,X_H)=0$，由此得到常量。对于换坐标后的方程，$\omega$ 由命题 2.2 保持，$dH$ 的配对值由链式法则保持，所以推送后的向量场满足新坐标中的同一个定义；唯一性保证无须再添加补偿项。

## 2.3 何时可以从速度换到动量

**定义 2.5（Legendre 映射）。** 设 $L(q,v)$ 是定义在 $U\times\mathbb R^d$ 上的光滑函数，称为 Lagrange 函数。沿构形曲线 $q(t)$，Euler–Lagrange 方程为
$$
\frac{d}{dt}\nabla_v L(q(t),\dot q(t))=\nabla_q L(q(t),\dot q(t)).
$$
Legendre 映射定义为 $\mathcal F L(q,v)=(q,\nabla_v L(q,v))$。

**定理 2.6（正则处的动力学等价）。** 若在某一点 $(q_0,v_0)$ 处矩阵 $D^2_{vv}L$ 可逆，那么在该点的某个开邻域上，$\mathcal F L$ 是到一个相空间开集 $\Omega$ 的微分同胚。记逆映射为 $(q,p)\mapsto(q,v(q,p))$，并在 $\Omega$ 上定义
$$
H(q,p)=p^\top v(q,p)-L(q,v(q,p)).
$$
在这个邻域内，Euler–Lagrange 解 $q(t)$ 与 Hamilton 解 $(q(t),p(t))$ 通过 $p(t)=\nabla_v L(q(t),\dot q(t))$ 对应。该结论不声称局部逆一定能延伸到全部动量。

**证明。** $\mathcal F L$ 的全导数是块下三角矩阵，其两个对角块为 $I_d$ 和 $D^2_{vv}L$。逆函数定理给出局部逆，而且第一分量仍为 $q$。对 $H$ 求微分，
$$
dH=v^\top dp-\nabla_q L(q,v)^\top dq+
\bigl(p-\nabla_v L(q,v)\bigr)^\top dv
=v^\top dp-\nabla_q L(q,v)^\top dq .
$$
最后一项消失恰因为这里的 $v$ 是 Legendre 映射的逆。于是命题 2.4 的方程是 $\dot q=v(q,p)$ 和 $\dot p=\nabla_q L(q,v(q,p))$。对 Euler–Lagrange 解，取定义中的 $p$ 以后第一式自动成立，第二式就是原方程。反之，Hamilton 解的第一式识别 $v$ 为 $\dot q$，于是第二式结合逆映射的定义给出 Euler–Lagrange 方程。

**推论 2.7（二次动能的全纤维逆）。** 若 $L(q,v)=\tfrac12 v^\top M(q)v-V(q)$，其中 $M(q)$ 是光滑的实对称正定矩阵，则同一个 $q$ 处的动量可以取任意值，且
$$
p=M(q)v,\qquad
H(q,p)=\tfrac12 p^\top M(q)^{-1}p+V(q).
$$

**证明。** 直接求导得 $p=M(q)v$。正定性给出全纤维逆 $v=M(q)^{-1}p$，并且矩阵取逆在可逆矩阵上光滑。代回定理 2.6 中的定义即得公式。

**例题 2.8（同一个振子，两套 Hamilton 方程）。** 在 $x>0$ 的区域，令 $x=e^q$。由 $L_x(x,\dot x)=(\dot x^2-x^2)/2$ 得
$$
L(q,v)=\tfrac12 e^{2q}(v^2-1),\qquad
p=e^{2q}v,\qquad
H(q,p)=\tfrac12e^{-2q}p^2+\tfrac12e^{2q}.
$$
因此 $\dot q=e^{-2q}p$、$\dot p=e^{-2q}p^2-e^{2q}$。令 $P=e^{-q}p$，有 $P\,dx=p\,dq$，且
$$
\dot x=e^q\dot q=P,\qquad
\dot P=e^{-q}(\dot p-p\dot q)=-e^q=-x.
$$
这正是在 $x>0$ 用 $(x,P)$ 解的标准振子方程。若轨迹离开正半轴，只是 $q$ 这套坐标不能继续使用，不表示振子方程在那里失效。

## 2.4 流保住的不只是体积

**定理 2.9（Hamilton 流保持辛形式）。** 设 $\Phi_t$ 是定义 2.3 中向量场的局部流。在初值到时刻 $t$ 的解存在并保持在 $\Omega$ 内的地方，$\Phi_t$ 保持 $\omega$，且 $\det D\Phi_t=1$。特别地，能由流推到时刻 $t$ 的相空间区域保持其通常的 $2d$ 维体积。

**证明。** 把坐标按 $z=(q,p)$ 排列，令
$$
J=\begin{pmatrix}0&I_d\\-I_d&0\end{pmatrix}.
$$
此时 $\omega(Y,Z)=Y^\top JZ$，命题 2.4 写作 $X_H=J\nabla H$。在局部流轨迹上，设 $A_t=D^2 H(\Phi_t(z))$。它是对称矩阵，而且 $DX_H(\Phi_t(z))=JA_t$。把流方程对初值求导，$S_t=D\Phi_t(z)$ 满足 $\dot S_t=JA_t S_t$、$S_0=I_{2d}$。由 $J^\top=-J$、$J^2=-I_{2d}$，
$$
\frac{d}{dt}(S_t^\top J S_t)
=S_t^\top\bigl((JA_t)^\top J+J(JA_t)\bigr)S_t
=S_t^\top(A_t-A_t)S_t=0 .
$$
故 $S_t^\top J S_t=J$，也就是保持二形式。两边取行列式得 $(\det S_t)^2=1$。沿时间连续且初值为 $1$，所以 $\det S_t=1$。局部流在其定义域内有逆流，按换元公式得到体积结论。

若只检验体积不变，在维数至少为四时并不能判定是否保持 $\omega$，见练习 2.5。下一章会用辛形式来比较两个向量场：一个给出演化，一个给出对称变换。

## 继续阅读

- David Tong，[The Hamiltonian Formalism](https://davidtong.org/teaching/classical-dynamics/dynhtml/S4)，可并读 Legendre 变换、Hamilton 方程和 Liouville 定理。
- Jerrold E. Marsden、Tudor S. Ratiu，[Introduction to Mechanics and Symmetry](https://authors.library.caltech.edu/records/j9zf6-n7a11)，余切丛章节从坐标形式进到一般流形。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1（剪切坐标不是剪切动量）。** 在二维构形空间令 $Q^1=q^1$、$Q^2=q^2+(q^1)^2$。求保持标准一形式所需的 $(P_1,P_2)$。若误取 $P=p$，在新坐标的 $\sum_i dQ^i\wedge dP_i$ 拉回到旧坐标以后，多出什么项？

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2（质量随位置变化）。** 设 $L(q,v)=\tfrac12(1+q^2)v^2-\tfrac12 q^2$。计算 $p,H$ 和 Hamilton 方程，消去 $p$，并直接从 Euler–Lagrange 方程核对所得到的二阶方程。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3（正定二阶导数不保证动量取遍实数）。** 设 $L(v)=\sqrt{1+v^2}$，与位置无关。求 $L''(v)$、Legendre 映射的动量像集和该像集上的 Hamilton 函数。解释为什么这不违反定理 2.6。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4（直接检查振子的流）。** 设 $H(q,p)=p^2/(2m)+kq^2/2$，$m,k>0$。求流 $\Phi_t$ 的二阶矩阵并直接算行列式。用 Hamilton 方程或矩阵核对二次能量保持。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5（体积保持不等于辛保持）。** 在坐标 $(q^1,q^2,p_1,p_2)$ 中，令 $\Psi_t(q^1,q^2,p_1,p_2)=(e^t q^1,e^{-t}q^2,p_1,p_2)$。求其 Jacobian 行列式和拉回的二形式 $\Psi_t^*\omega$。判定什么时候 $\Psi_t$ 保持标准辛形式，并说明这个一参数变换为什么不是 Hamilton 流。

</div>
