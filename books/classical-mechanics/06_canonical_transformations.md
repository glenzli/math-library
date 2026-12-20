# 第六章　正则变换与 Poisson 括号

给弹簧振子画相图时，可以把位置轴上的读数都放大一倍。图上的轨迹随之横向拉长，钟表却没变。若把新坐标取成 $Q=2q$、$P=p$，把能量也用 $Q,P$ 写出来，再原样套用 Hamilton 方程，算出的点还会在原来的时刻到达图上相应的位置吗？

换坐标当然不妨碍我们标记一个点。可是，用能量求运动时，还得知道位置和动量是怎样配对的。旧坐标里，位置与动量的 Poisson 括号等于 $1$。这个很小的计算，恰好能检验放大位置以后，动量是否也得换一种记法。进一步看，同一个检验还可以用相点附近的有向面积来做。

## 6.1 先算括号，还是先换坐标

设 $n\ge 1$，$U,V$ 是 $\mathbb R^{2n}$ 中的非空开集。旧点记为 $x=(q,p)$，新点记为 $y=(Q,P)$。我们总把 $n$ 个位置分量排在 $n$ 个动量分量之前，并用列向量表示。坐标变换 $\Phi:U\to V$ 不显含时间，且是 $C^2$ 局部微分同胚。也就是说，$\Phi$ 是 $C^2$ 映射，每个 $x\in U$ 都有一个开邻域，使 $\Phi$ 在这个邻域上是到 $V$ 中某个开邻域的双射，且有 $C^2$ 逆。对局部逆的复合式求导可知，$A(x)=D\Phi(x)$ 可逆。这并不要求 $\Phi$ 在整个 $U$ 上单射。

取[第五章](05_poisson_brackets_in_canonical_coordinates.md)定义 5.1 中的时间无关情形。对开域 $U$ 上任意实值 $C^1$ 函数 $F,G$，Poisson 括号是连续函数
$$
\{F,G\}_U
=\sum_{i=1}^n
\left(
\frac{\partial F}{\partial q_i}\frac{\partial G}{\partial p_i}
-\frac{\partial F}{\partial p_i}\frac{\partial G}{\partial q_i}
\right).
\tag{6.1}
$$
在 $V$ 上用同一公式，只把偏导改为对 $Q_i,P_i$ 求偏导。若 $F$ 原来是 $V$ 上的函数，那么在旧坐标里读到的同一个量是 $F\circ\Phi$。函数值按这个办法对应起来，不代表由偏导组成的括号也会对应起来。

**定义 6.1（保持 Poisson 括号）。** 设 $n\ge 1$，$U,V\subset\mathbb R^{2n}$ 是配有上述坐标的非空开集，$\Phi:U\to V$ 是 $C^2$ 局部微分同胚。若对任意 $F,G\in C^1(V,\mathbb R)$，都有
$$
\{F\circ\Phi,G\circ\Phi\}_U=\{F,G\}_V\circ\Phi,
$$
就称 $\Phi$ 保持 Poisson 括号。

等式两边都在 $U$ 上取值。右边是先在新坐标中算括号，再到 $y=\Phi(x)$ 处读数；左边是先把两个函数写回旧坐标，再在 $x$ 处计算。条件针对任意一对函数，不是只针对某条运动轨迹，或某个恰好算得一样的能量函数。

**例题 6.1（位置与动量的缩放）。** 在 $U=V=\mathbb R^2$ 上设 $\Phi(q,p)=(aq,bp)$，其中 $a,b$ 是实常数。何时它是保持 Poisson 括号的局部微分同胚？

**解。** 若 $ab=0$，导数不可逆。即使只检验坐标括号，也有 $\{aq,bp\}_U=0$，而 $\{Q,P\}_V=1$。若 $ab\ne 0$，逆映射为 $(Q,P)\mapsto(Q/a,P/b)$。对任意 $F,G\in C^1(V,\mathbb R)$，由链式法则，对拉回后的函数求一次 $q$ 偏导带出一个 $a$，求一次 $p$ 偏导带出一个 $b$。代入式 (6.1)，得到
$$
\{F\circ\Phi,G\circ\Phi\}_U=ab\,\{F,G\}_V\circ\Phi.
$$
所以 $ab=1$ 足以保证括号不变；取 $F=Q$、$G=P$ 又知这是必要条件。开头的 $Q=2q$ 若要通过检验，在这类缩放中就必须配上 $P=p/2$。

## 6.2 两个位移的面积怎样变

缩放例中出现的是两个方向的倍率之积。一般的坐标变换却会把一个位置方向的位移变成位置和动量的混合位移。为了比较变化前后，可以在同一个相点取两个位移，把它们投影到每个 $(q_i,p_i)$ 平面，算出各自张成的平行四边形的有向面积，再把这些数相加。交换两个位移的次序会改变符号；如果它们共线，所得的数就是零。

**定义 6.2（标准辛形式与正则变换）。** 设 $n\ge 1$，$U,V\subset\mathbb R^{2n}$ 是配有上述坐标的非空开集。定义标准辛形式
$$
\omega_U=\sum_{i=1}^n dq_i\wedge dp_i,\qquad
\omega_V=\sum_{i=1}^n dQ_i\wedge dP_i.
$$
第一式的含义是：对任意 $x\in U$ 和位移列向量 $u=(u_q,u_p)$、$v=(v_q,v_p)$，
$$
(\omega_U)_x(u,v)
=\sum_{i=1}^n\bigl((u_q)_i(v_p)_i-(v_q)_i(u_p)_i\bigr).
$$
第二式在新坐标中按同样的规则取值。对 $C^2$ 局部微分同胚 $\Phi:U\to V$，定义拉回形式
$$
(\Phi^*\omega_V)_x(u,v)
=(\omega_V)_{\Phi(x)}(D\Phi(x)u,D\Phi(x)v).
$$
若对每个 $x\in U$ 和每一对 $u,v\in\mathbb R^{2n}$，这个值都等于 $(\omega_U)_x(u,v)$，就称 $\Phi$ 保持辛形式，或称 $\Phi$ 为**正则变换**。

定义里用的是导数，因为比较的是同一个相点出发的位移方向，而不是拿两个相隔有限距离的点做差。令 $I_n$ 为 $n$ 阶单位矩阵，记
$$
J=\begin{pmatrix}0&I_n\\-I_n&0\end{pmatrix}.
$$
在两套坐标中，辛形式都由同一个矩阵表示：$(\omega_U)_x(u,v)=u^{\mathsf T}Jv$，在 $V$ 上也是如此。块矩阵乘法给出 $J^2=-I_{2n}$，所以 $J^{-1}=-J$。这也说明这个配对没有漏掉任何非零位移：若 $u\ne0$，取 $v=-Ju$，就有 $u^{\mathsf T}Jv=u^{\mathsf T}u>0$。在例题 6.1 中，有向面积恰好乘以 $ab$；一般情形则要比较整个矩阵。

**命题 6.1（辛形式与 Poisson 括号的等价检验）。** 设 $n\ge 1$，$U,V\subset\mathbb R^{2n}$ 是配有上述坐标的非空开集，$\Phi:U\to V$ 是 $C^2$ 局部微分同胚。记 $\widehat Q_i=Q_i\circ\Phi$、$\widehat P_i=P_i\circ\Phi$。下列三项等价：

1. $\Phi^*\omega_V=\omega_U$。
2. 对所有 $F,G\in C^1(V,\mathbb R)$，都有 $\{F\circ\Phi,G\circ\Phi\}_U=\{F,G\}_V\circ\Phi$。
3. 对所有 $1\le i,j\le n$，在 $U$ 上都有
   $$
   \{\widehat Q_i,\widehat Q_j\}_U=0,\qquad
   \{\widehat P_i,\widehat P_j\}_U=0,\qquad
   \{\widehat Q_i,\widehat P_j\}_U=\delta_{ij},
   $$
   其中 $\delta_{ij}$ 在 $i=j$ 时为 $1$，否则为 $0$。

**证明。** 固定任意 $x\in U$，记 $y=\Phi(x)$、$A=D\Phi(x)$。由定义 6.2，拉回形式在 $u,v$ 上的值是
$$
(Au)^{\mathsf T}J(Av)=u^{\mathsf T}A^{\mathsf T}JAv.
$$
要使这个值对每一对 $u,v$ 都等于 $u^{\mathsf T}Jv$，充分条件是两边矩阵相同；反过来，分别令 $u,v$ 取各个标准基向量，就读出矩阵的每一个元素。因此第 1 项恰好要求在每个 $x$ 处都有
$$
A^{\mathsf T}JA=J.
\tag{6.2}
$$

再看括号。梯度用列向量表示，式 (6.1) 在 $V$ 上可写成 $\{F,G\}_V=(\nabla_y F)^{\mathsf T}J\nabla_y G$。链式法则给出
$$
\nabla_x(F\circ\Phi)(x)=A^{\mathsf T}\nabla_y F(y),
$$
所以
$$
\{F\circ\Phi,G\circ\Phi\}_U(x)
=\nabla_y F(y)^{\mathsf T}AJA^{\mathsf T}\nabla_y G(y).
$$
这里要比较的是 $AJA^{\mathsf T}$ 与 $J$。若二者相同，任意 $F,G$ 的括号都保持。反过来，只取 $F,G$ 为目标域的坐标函数，它们的梯度就遍历了标准基向量，足以读出 $AJA^{\mathsf T}$ 的全部元素。第 3 项列出的正是这些元素应有的值；没有另列的 $\{\widehat P_i,\widehat Q_j\}_U$ 由式 (6.1) 的反对称性确定。因此第 2、3 项都等价于在每个 $x$ 处有
$$
AJA^{\mathsf T}=J.
\tag{6.3}
$$

最后，由于 $A$ 可逆，式 (6.2) 两边取逆，等价于 $A^{-1}J^{-1}(A^{\mathsf T})^{-1}=J^{-1}$。代入 $J^{-1}=-J$，再左乘 $A$、右乘 $A^{\mathsf T}$，就得到式 (6.3)。这些步骤都可逆，故两式等价。所取的 $x$ 任意，三项在整个 $U$ 上等价。

两次计算中，转置出现在不同的位置：位移由 $A$ 推到新坐标，函数梯度却由 $A^{\mathsf T}$ 拉回旧坐标。计算时不必把这两步混成一条规则。实际判定也有两种做法：已有导数矩阵时，可以直接用式 (6.2)；新坐标是几个简单函数时，逐个算坐标括号往往更快。

## 6.3 动量剪切：可逆还不够

如果位置不动，只在每个位置给动量加一个偏移量，那么把同一个量减掉就能还原。这种换法虽然一定可逆，但相邻位置处的偏移量可以各不相同。正则性的限制就出在这些偏移量随位置的变化上。

**例题 6.2（依赖位置的动量剪切）。** 设 $n\ge1$，$D\subset\mathbb R^n$ 是非空开集，$f\in C^2(D,\mathbb R^n)$。在 $U=V=D\times\mathbb R^n$ 上取
$$
\Phi_f(q,p)=(q,p+f(q)).
$$
求它成为正则变换的充要条件。

**解。** 逆映射为 $(Q,P)\mapsto(Q,P-f(Q))$，也是 $C^2$，故局部微分同胚的条件已经满足。记 $B=Df(q)$，其中 $B_{ij}=\partial f_i/\partial q_j$。下列矩阵中的 $I$ 为 $I_n$：
$$
A=\begin{pmatrix}I&0\\B&I\end{pmatrix},\qquad
A^{\mathsf T}JA
=\begin{pmatrix}I&B^{\mathsf T}\\0&I\end{pmatrix}
 \begin{pmatrix}B&I\\-I&0\end{pmatrix}
=\begin{pmatrix}B-B^{\mathsf T}&I\\-I&0\end{pmatrix}.
$$
由命题 6.1 的式 (6.2)，$\Phi_f$ 正则当且仅当 $Df(q)$ 在每个 $q\in D$ 处都对称。这一条件也可以直接从式 (6.1) 读出来：位置之间的括号仍为零，位置与动量的括号仍为 $\delta_{ij}$，但两个新动量的括号是
$$
\{p_i+f_i(q),p_j+f_j(q)\}_U
=\frac{\partial f_i}{\partial q_j}-\frac{\partial f_j}{\partial q_i}.
$$
因此，真的需要比较的是交叉变化。例如，若 $f=\nabla S$ 且 $S\in C^3(D,\mathbb R)$，则 $Df$ 是 $S$ 的 Hessian 矩阵。二阶混合偏导连续，交换求导次序不改变其值，所以这种剪切正则。若 $n=1$，$Df$ 只有一个元素，不论 $f$ 是不是常数，剪切都正则。

在一对变量中，设 $A=\begin{pmatrix}a&b\\c&d\end{pmatrix}$。乘开式 (6.2) 的左端，得到
$$
A^{\mathsf T}JA=\begin{pmatrix}0&ad-bc\\bc-ad&0\end{pmatrix}
=(\det A)J.
$$
此时只须检验**有向**面积的倍率是否为 $1$。但在两对变量中，整个相空间的体积不变，不能替代对各个配对的检验。

**例题 6.3（行列式为 $1$ 的反例）。** 在 $U=V=\mathbb R^4$ 中取两对变量，令 $f(q_1,q_2)=(q_2,0)$，考察例题 6.2 的剪切。证明它的导数行列式恒为 $1$，但它不是正则变换。

**解。** 由例题 6.2，变换有全局 $C^2$ 逆，且导数矩阵为块下三角矩阵，两个对角块都是 $I_2$，故行列式恒为 $1$。但是新动量写回旧坐标后是 $p_1+q_2$ 和 $p_2$，由式 (6.1) 得
$$
\{p_1+q_2,p_2\}_U=\{q_2,p_2\}_U=1,
\qquad
\{P_1,P_2\}_V=0.
$$
这违反了命题 6.1 的第 3 项。即便变换全局可逆且局部体积倍率为 $1$，也可能破坏动量之间原有的配对关系。

## 6.4 在新坐标中使用 Hamilton 方程

现在可以回到开头关于时间的问题。同一个相点在两套坐标中应有同一个 Hamilton 函数值，所以新函数 $K$ 应满足 $K(\Phi(x))=H(x)$。如果坐标变换只有局部逆，就先在有逆的那一块上改写 $H$。接下来要问的是：用 $K$ 写出的标准方程，是否正好描述原来那条运动？

**命题 6.2（正则变换下的 Hamilton 方程）。** 设 $n\ge1$，$U,V\subset\mathbb R^{2n}$ 是配有上述坐标的非空开集，$\Phi:U\to V$ 是不显含时间的正则 $C^2$ 局部微分同胚。设 $H\in C^2(U,\mathbb R)$ 不显含时间，$U_0\subset U$、$W\subset V$ 为开集，且 $\Phi|_{U_0}:U_0\to W$ 是 $C^2$ 微分同胚。令 $K=H\circ(\Phi|_{U_0})^{-1}$。对任意开时间区间上的 $C^1$ 曲线 $x(t)\in U_0$，$x(t)$ 满足 $H$ 的 Hamilton 方程，当且仅当 $y(t)=\Phi(x(t))$ 满足 $K$ 的 Hamilton 方程，时间参数不变。

**证明。** 用到的是[第五章](05_poisson_brackets_in_canonical_coordinates.md)式 (5.1) 的时间无关情形：给定不显含时间的 $C^2$ 函数 $H$，方程为 $\dot q_i=\partial H/\partial p_i$、$\dot p_i=-\partial H/\partial q_i$，合写成 $\dot x=J\nabla_x H(x)$。$K$ 也是 $C^2$，在 $W$ 中的方程同样写成 $\dot y=J\nabla_y K(y)$。

在 $U_0$ 上，$H=K\circ\Phi$。令 $A=D\Phi(x(t))$，对曲线和函数分别用链式法则，得到 $\dot y=A\dot x$ 和 $\nabla_x H=A^{\mathsf T}\nabla_y K$。由正则性和命题 6.1 的式 (6.3)，$AJA^{\mathsf T}=J$，因此
$$
\dot y-J\nabla_y K(y)
=A\bigl(\dot x-J\nabla_x H(x)\bigr).
$$
$A$ 可逆，故等式一边为零当且仅当另一边为零。这给出同一时间参数下的双向结论。

**例题 6.4（同一时刻的振子）。** 对 $\mathbb R^2$ 上的振子 $H(q,p)=\tfrac12(p^2+q^2)$，分别用 $(Q,P)=(2q,p/2)$ 和 $(Q,P)=(2q,p)$ 改写能量。比较标准 Hamilton 方程与原运动的直接换算。

**解。** 第一种换法由例题 6.1 知是正则的。新函数是 $K(Q,P)=2P^2+Q^2/8$，所以标准方程给出 $\dot Q=4P$、$\dot P=-Q/4$。从旧方程 $\dot q=p$、$\dot p=-q$ 直接换算，$\dot Q=2p=4P$，$\dot P=-q/2=-Q/4$，两者一致。

第二种换法下，能量的数值也能正确改写为 $\widetilde K(Q,P)=P^2/2+Q^2/8$。但若把它代入标准方程，得到的是 $\dot Q=P$、$\dot P=-Q/4$；从原运动直接换算却是 $\dot Q=2P$、$\dot P=-Q/2$。在非原点处，后者的速度恰是前者的两倍。问题不在相图上的点标错了，而在沿着图走时，用错了能量偏导与速度之间的关系。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 设 $U=V=(0,\infty)\times\mathbb R$，$a,b\in C^2((0,\infty),\mathbb R)$，取 $Q=q^2$、$P=a(q)p+b(q)$。分别求此映射成为局部微分同胚和成为正则变换的充要条件。若在包含某个 $q=0$ 的点的开域中仍坚持 $Q=q^2$，可否另选一个 $C^2$ 函数 $P(q,p)$，使变换在该点附近成为局部微分同胚？

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 设 $n\ge1$，$B,C$ 为实 $n\times n$ 矩阵。在 $\mathbb R^{2n}$ 上先设 $Q=q+Bp$，再设 $P=p+CQ$。写出逆映射，并用坐标括号证明：整个变换正则，当且仅当 $B,C$ 都是对称矩阵。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 设 $n\ge1$，开集 $D\subset\mathbb R^n$ 含原点，且对任意 $q\in D$ 和 $0\le t\le1$ 都有 $tq\in D$。已知 $f\in C^2(D,\mathbb R^n)$，并且 $(q,p)\mapsto(q,p+f(q))$ 在 $D\times\mathbb R^n$ 上正则。证明
$$
S(q)=\int_0^1 f(tq)\cdot q\,dt
$$
是一个 $C^3$ 函数，且 $\nabla S=f$。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 设 $a,b\in\mathbb R$，在 $\mathbb R^2$ 上给定
$$
H(q,p)=\tfrac12 p^2+aqp+\tfrac12 bq^2.
$$
说明 $Q=q$、$P=p+cq$ 对每个实常数 $c$ 都是正则变换，并找出使新 Hamilton 函数不含 $QP$ 项的 $c$。在这组新坐标中，给定初值 $Q(0)=Q_0$、$P(0)=P_0$，按 $b-a^2$ 的正、零、负三种情形求 $Q(t),P(t)$。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 设 $U=(0,\infty)\times\mathbb R$，$V=\mathbb R^2\setminus\{(0,0)\}$，取
$$
\Phi(q,p)=\bigl(\sqrt{2q}\cos p,\sqrt{2q}\sin p\bigr).
$$
这与《数学分析》第十二章反例 12.7 的局部逆现象有关，但现在还要检验正则性和 Hamilton 函数。证明 $\Phi:U\to V$ 是满射的正则变换，却不是单射。再证明：给定 $H\in C^2(U,\mathbb R)$，存在单值 $K\in C^2(V,\mathbb R)$ 使 $K\circ\Phi=H$，当且仅当 $H(q,p+2\pi)=H(q,p)$ 对所有 $(q,p)\in U$ 成立。用此结论检验 $H(q,p)=p$。

</div>
