# 第四十三章　参数变了，怎样量出那条隐函数到底移动多少

逆映射证书把目标位置看成输入。更一般时，参数会改变方程本身，每一份输入都要重新选一条局部解支。若一整块参数区域可以共用同一中心、预条件矩阵和收缩常数，就不会在来回求解时偷偷跳到别的根。这个共用证书还可用来回答下一问：参数有读数误差，或灵敏度只算了有限级数，最后的解与导数分别差多少？

## 43.1 同一个球，给每个参数唯一一个解

设 $m,n\ge1$。参数域 $U\subseteq\mathbb R^m$ 为非空凸集，未知量的闭球为 $K=\{x\in\mathbb R^n:\|x-x_0\|\le r\}$，$r>0$。两个空间各用固定范数。设 $F$ 在 $U\times K$ 的开邻域上为 $C^1$，值在 $\mathbb R^n$，且有同一个可逆矩阵 $B$ 与 $0\le q<1$，使
$$
\|I-BD_xF(p,x)\|\le q\quad((p,x)\in U\times K),\qquad
\|BF(p,x_0)\|\le(1-q)r\quad(p\in U).
$$
$D_xF(p,x)$ 在参数 $p$ 固定时沿未知量方向求导，$D_pF(p,x)$ 在 $x$ 固定时沿参数方向求导；分别为 $n\times n$ 和 $n\times m$ 的矩阵。若把固定的输入槽换掉，就会把两侧导数混成不同类型的量。

逐个用定理 42.1，得到唯一 $x(p)\in K$ 使 $F(p,x(p))=0$。设进一步有
$$
\|BD_pF(p,x)\|\le L\quad((p,x)\in U\times K).
$$
对固定 $p,p'\in U$，先在 $p$ 不动时用下界复核 $x(p),x(p')$，后在 $x(p')$ 不动时沿参数线段积分。这样
$$
\begin{aligned}
(1-q)\|x(p)-x(p')\|
&\le\|B(F(p,x(p'))-F(p,x(p)))\|\\
&=\|B(F(p,x(p'))-F(p',x(p')))\|\\
&\le L\|p-p'\|.
\end{aligned}
$$
第一行使用冻结同一参数后的逆估计；第二行用两条不同的零点方程；第三行才使用参数导数。由此得到整条认证支的 Lipschitz 模 $L/(1-q)$，不是对未限定的其他解支的估计。

## 43.2 在内部参数处，灵敏度不是一个待猜的矩阵

**定理 43.1（认证支的导数）。** 在上述条件下，$x(p)$ 在 $U$ 的内部可微，且
$$
D x(p)=-[D_xF(p,x(p))]^{-1}D_pF(p,x(p)).
$$

**证明。** 设 $p$ 在内部、$\Delta p$ 足够小，令 $\Delta x=x(p+\Delta p)-x(p)$。前节估计给 $\|\Delta x\|\le L\|\Delta p\|/(1-q)$。对两条方程相减并在 $(p,x(p))$ 处作一阶展开，
$$
0=D_pF(p,x(p))\Delta p+D_xF(p,x(p))\Delta x
  +o(\|\Delta p\|+\|\Delta x\|).
$$
因为 $\Delta x=O(\|\Delta p\|)$，余项是 $o(\|\Delta p\|)$。由 $\|I-BD_xF(p,x(p))\|<1$，Neumann 级数给出 $BD_xF(p,x(p))$ 的逆；$B$ 可逆，故 $D_xF(p,x(p))$ 也可逆。移项并左乘逆矩阵即得主线性项和所需小量。$\square$

只在边界知道参数的单侧变化时，不能由这一段直接声称有定义在某个开邻域的逆解。若 $U$ 的内部为空，前一节的稳定性估计依然适用，但这一导数表述不会凭空造出横穿 $U$ 的方向。

## 43.3 用近似根算灵敏度，分别计两份误差

固定一个内部参数 $p$。令 $C(z)=BD_xF(p,z)$、$D(z)=BD_pF(p,z)$，这里 $p$ 不随 $z\in K$ 变化。设 $C,D$ 在 $K$ 上分别有 Lipschitz 常数 $M_x,M_p$。若近似根 $\widehat x\in K$ 通过第 42 章的残差核对，得到 $\|\widehat x-x(p)\|\le\varepsilon$，则可用截断
$$
S_N(\widehat x)=\sum_{j=0}^N(I-C(\widehat x))^j,\qquad
\widehat J=-S_N(\widehat x)D(\widehat x).
$$
第一份误差是还没算完 Neumann 级数，界为 $Lq^{N+1}/(1-q)$。第二份误差来自把真根替成近似根：对 $C_*=C(x(p))$、$\widehat C=C(\widehat x)$，逆矩阵恒等式给
$$
\|\widehat C^{-1}-C_*^{-1}\|
\le\|\widehat C^{-1}\|\,\|\widehat C-C_*\|\,\|C_*^{-1}\|
\le\frac{M_x\varepsilon}{(1-q)^2}.
$$
将 $D(\widehat x)$ 与 $D(x(p))$ 的差按 $M_p\varepsilon$ 计入，再与截断项相加，有
$$
\|\widehat J-Dx(p)\|
\le \frac{Lq^{N+1}}{1-q}
+\left(\frac{M_p}{1-q}+\frac{LM_x}{(1-q)^2}\right)\varepsilon.
$$
这条界把增加级数项数和改善根精度分开，不能靠前一种操作单独消掉第二项。若实际矩阵读数或矩阵乘法还带额外舍入误差，应另用经认证的包围加入；上式只计算所定义的精确截断和根位置误差。

## 43.4 练习

<div data-mb-exercise="ch43-ex01">

**43.1** 对 $F(p,x)=x+x^2/4-p$，取 $B=1$、$x_0=0$、$r=1$、$p\in[-1/4,1/4]$。给出 $q,L$ 的可用值、认证支的 Lipschitz 上界与内部导数，并算出 $x'(0)$。

</div>

<div data-mb-exercise="ch43-ex02">

**43.2** 延续 43.1，固定 $p=1/4$，取 $\widehat x=1/4$。用残差求根误差上界，写出 $N=1$ 时的 $\widehat J$。固定这个边界参数，暂把所求灵敏度理解为同一根支向所在开邻域的局部延拓，并说明为何严格余量允许此延拓。用统一常数估计灵敏度误差。

</div>

<div data-mb-exercise="ch43-ex03">

**43.3** 考虑 $F(p,x)=x^3-p$。根对每个实参数唯一，却不是 $p=0$ 附近的 Lipschitz 函数。指出所给例子在哪个点违反统一冻结雅可比条件，并算出差商为何发散。

</div>

<div data-mb-exercise="ch43-ex04">

**43.4** 取 $F(p,x)=A x-Cp$，其中 $A$ 是给定的可逆 $n\times n$ 矩阵，$C$ 是 $n\times m$ 矩阵。用 $B=A^{-1}$、中心为零，写出认证参数区域和 $D x(p)$。若固定只改变参数第 $j$ 槽，哪一列决定响应？

</div>

<div data-mb-exercise="ch43-ex05">

**43.5** 设真实参数 $p$ 与读到的 $\widetilde p$ 都在认证参数域，且 $\|p-\widetilde p\|\le\delta$。若 $z\in K$ 满足 $\|BF(\widetilde p,z)\|\le\eta$，给出 $\|z-x(p)\|$ 的上界并区分两项误差来源。

</div>
