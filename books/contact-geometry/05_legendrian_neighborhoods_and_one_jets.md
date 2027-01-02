# 第五章　Legendrian 邻域与一阶喷流

第二章从前投影的斜率找回了三维 Legendrian 曲线遗漏的坐标。但那里的坐标只是某一小段曲线周围的。若一条光滑闭曲线绕过很多坐标图，能否用同一个模型描述整条曲线附近？更一般地，若接触流形的维数是 $2n+1$，一张 $n$ 维的 Legendrian 子流形周围，需要记住哪些数据？

答案不是再选一张坐标图，而是在子流形的每一点放一个余切纤维，再加一个高度。下面先说明模型为什么自然，再证明它确实描述了整个紧子流形的一个邻域。证明只用到管状邻域和一个固定零截面的相对 Moser 方程。

## 5.1 一阶喷流的典范接触形式

设 $L$ 是光滑 $n$ 维流形，余切丛投影记作 $\pi:T^*L\to L$。典范一形式 $\theta$ 的定义不依赖坐标：
$$
\theta_{(q,p)}(v)=p(d\pi_{(q,p)}v),
\qquad p\in T_q^*L.
$$
在 $J^1L=T^*L\times\mathbb R_z$ 上省略从 $T^*L$ 拉回 $\theta$ 的记号，令
$$
\beta_0=dz-\theta.
\tag{5.1}
$$
局部有 $\theta=\sum_i p_i\,dq^i$ 和 $d\beta_0=\sum_i dq^i\wedge dp_i$。因此 $\beta_0\wedge(d\beta_0)^n$ 等于 $dz\wedge(d\beta_0)^n$ 且处处非零，Reeb 场为 $\partial_z$。这里的 $J^1L$ 称为**一阶喷流空间**：一个点装的是位置、线性变化和函数值，而不要求整个空间中的每一点属于同一个函数。

在 $(M^{2n+1},\alpha)$ 中，若 $n$ 维子流形 $L$ 的所有切向量都落在 $\xi=\ker\alpha$，就称 $L$ 为 **Legendrian 子流形**。不仅 $\alpha$ 在 $TL$ 上为零，$d\alpha$ 也在 $TL\times TL$ 上为零，这是因为拉回与外微分交换。另一方面，$d\alpha|_\xi$ 非退化；一个使二形式取零的子空间的维数最多为 $\frac12\dim\xi=n$。因而 $TL$ 在 $\xi|_L$ 中已经是最大维的各向同性子丛，即 Lagrangian 子丛。

**命题 5.1（整张图何时是 Legendrian）。** 在 $J^1L$ 中，截面 $q\mapsto(q,\eta_q,h(q))$ 是 Legendrian，当且仅当 $\eta=dh$。所以函数 $f$ 的一阶喷流图
$$
j^1f(q)=(q,df_q,f(q))
\tag{5.2}
$$
是 Legendrian；其中 $j^1 0$ 是零截面。若 $\eta$ 已给定且闭，存在全局高度的充要条件是 $\eta$ 恰当，而不只是局部有原函数。

**证明。** 截面拉回 $\theta$ 等于 $\eta$，拉回 $dz$ 等于 $dh$，故拉回 $\beta_0$ 等于 $dh-\eta$。截面的底点投影是恒等映射，所以它是嵌入，维数也符合定义。若一个 Legendrian 子流形到 $L$ 的底点投影是微分同胚，先取这个投影的逆便得到这样的截面。

**例题 5.2（相同斜率不表示同一点）。** 在 $L=S^1=\mathbb R/2\pi\mathbb Z$ 上取 $f(q)=\cos q$，求从零截面到 $j^1f$ 的正时间 Reeb 弦。

**解。** $\partial_z$ 的轨道固定 $(q,p)$。要从零截面出发到 $j^1f$，须有 $df_q=-\sin q\,dq=0$，只可能在 $q=0,\pi$。高度增量分别为 $1,-1$；只有 $q=0$ 给出正时间弦，长度为 $1$。若改为从 $j^1f$ 到零截面，则正弦出现在 $q=\pi$。若是寻找相交点，还要增量为零，因此本例两张图不相交。这里的“长度”是 Reeb 流经过的时间，不需要给 $J^1L$ 选一个度量。

## 5.2 Legendrian 零截面的法向邻域模型

为了把模型上的零截面映到 $M$ 中的 $L$，底点的切向量必须原样保留。模型还带有变量 $p$ 所沿的竖直空间 $T_q^*L$，以及高度方向。希望在 $M$ 中也找出这两类方向，使 $\beta_0$ 与 $d\beta_0$ 的逐点值都对应。

**引理 5.3（配对的 Lagrangian 补）。** 设 $W$ 是带非退化交替形式 $\omega$ 的实辛向量丛，$V\subset W$ 为 Lagrangian 子丛。存在光滑的纤维线性映射 $p\mapsto c_p$，使
$$
W=V\oplus c(V^*),\qquad
\omega(u,c_p)=p(u),\qquad
\omega(c_p,c_{p'})=0.
\tag{5.3}
$$

**证明。** 先用任意丛度量取 $V$ 的补丛 $E$。因为 $V^\omega=V$，$e\mapsto\omega(\,\cdot\,,e)|_V$ 是 $E\to V^*$ 的逐点单射，维数相同，故为光滑同构。记 $e_p$ 为它的逆像，置 $B(p,p')=\omega(e_p,e_{p'})$。寻找修正 $c_p=e_p+b_p$，其中 $b_p\in V$，由
$$
p'(b_p)=-\tfrac12 B(p,p')\qquad(p'\in V^*)
$$
唯一确定。它依赖于 $p$ 和底点都光滑。原来的混合配对不变，而
$$
\omega(c_p,c_{p'})
=B(p,p')+p'(b_p)-p(b_{p'})=0,
$$
最后一步用到 $B$ 的反对称性。竖直投影到 $E$ 不变，故 $c(V^*)$ 仍是补丛。

在模型的零截面上，切丛有自然分解 $TL\oplus T^*L\oplus\mathbb R$。这里水平 $TL$ 来自零截面的切丛，竖直 $T^*L$ 来自余切纤维，不需要另选联络。令 $R_\alpha$ 为给定形式的 Reeb 场，应用引理于 $\xi|_L$，得到
$$
A_q(u,p,a)=u+c_p+a\,R_\alpha(q).
\tag{5.4}
$$
它是从模型切空间到 $T_qM$ 的线性同构。模型上的 $d\beta_0$ 在两个向量 $(u,p,a),(v,p',b)$ 上等于 $p'(u)-p(v)$，由 (5.3) 与 $d\alpha(R_\alpha,\cdot)=0$ 可见 $A_q^*d\alpha=d\beta_0$；同样 $A_q^*\alpha=\beta_0$。注意这里是在整条零截面上比较两边的**完整切空间**。如果只把形式拉回 $L$，两边早已都是零，读不出混合配对。

令 $Q=c(T^*L)\oplus\mathbb R R_\alpha$。它是 $TL$ 在 $TM|_L$ 中的补丛。选择使 $Q$ 沿 $L$ 正交于 $TL$ 的辅助黎曼度量：先在沿 $L$ 的直和上分别给度量，再在邻域内延拓局部正定矩阵并用分割统一拼接。用管状邻域定理，将 $Q$ 的零截面邻域映到 $M$；具体可用该度量的法向指数映射，它在零截面上的导数是 $(u,w)\mapsto u+w$。将其与 $(q,p,z)\mapsto c_p+z R_\alpha(q)$ 复合，得到邻域微分同胚 $\Phi$，其在零截面上的导数恰为 (5.4)。因此 $\beta_1=\Phi^*\alpha$ 与 $\beta_0$ 沿零截面满足
$$
(\beta_1)_q=(\beta_0)_q,\qquad
(d\beta_1)_q=(d\beta_0)_q.
\tag{5.5}
$$
这一步还没给出接触映射：两边只沿 $L$ 一致，离开 $L$ 后可以不同。

## 5.3 相对 Moser 方程与 Legendrian 邻域定理

**定理 5.4（紧 Legendrian 子流形的邻域）。** 设 $L\subset(M^{2n+1},\alpha)$ 是紧、无边界的嵌入 Legendrian 子流形。存在一个从 $J^1L$ 零截面的开邻域到 $M$ 中 $L$ 的开邻域的微分同胚 $\Psi$，在零截面上是给定嵌入，且
$$
\Psi^*\alpha=e^g\beta_0,\qquad g|_L=0.
\tag{5.6}
$$
所以邻域中的余定向接触平面场有同一个模型；本证明不要求所得映射严格保形式。

**证明。** 使用上节的 $\beta_0,\beta_1$，令 $\beta_s=(1-s)\beta_0+s\beta_1$，$0\le s\le1$。由 (5.5)，在零截面上每个 $\beta_s\wedge(d\beta_s)^n$ 都是同一非零形式。连续性和 $[0,1]\times L$ 的紧性给出零截面的公共开邻域 $U$，使 $\beta_s$ 在 $U$ 上对所有 $s$ 都接触。记 $\xi_s=\ker\beta_s$、$R_s=R_{\beta_s}$、$\dot\beta_s=\beta_1-\beta_0$。

解出唯一的 $Y_s\in\xi_s$，使对每个 $v\in\xi_s$ 有
$$
d\beta_s(Y_s,v)=-\dot\beta_s(v).
\tag{5.7}
$$
非退化性保证唯一、光滑；沿零截面 $\dot\beta_s=0$，故 $Y_s=0$。在全切空间上，$\dot\beta_s+\iota_{Y_s}d\beta_s$ 消掉 $\xi_s$，所以它等于 $k_s\beta_s$，其中 $k_s=\dot\beta_s(R_s)$。用 $\beta_s(Y_s)=0$ 和 Cartan 公式，这就给出
$$
\dot\beta_s+\mathcal L_{Y_s}\beta_s=k_s\beta_s.
$$
令 $\varphi_s$ 是 $Y_s$ 的非自治流，初值为恒等。零截面的点保持不动；常微分方程的连续依赖与紧性允许把初始邻域缩小，使每条轨道在整个时间区间 $[0,1]$ 内留在 $U$。也可先取等于 $1$ 的局部截断把 $Y_s$ 延成紧支场，再缩小初始邻域。沿流拉回得到
$$
\frac{d}{ds}\varphi_s^*\beta_s=(k_s\circ\varphi_s)\,\varphi_s^*\beta_s.
$$
逐点解标量方程可见 $\varphi_1^*\beta_1=e^g\beta_0$，$g(q)=\int_0^1 k_s(\varphi_s(q))\,ds$。沿零截面 $k_s=0$，故 $g|_L=0$。取 $\Psi=\Phi\circ\varphi_1$ 即得所求；流的逆由反时间方程给出，像是一个包含 $L$ 的开邻域。

定理只把“整条 $L$ 附近长什么样”统一起来，不把 $L$ 在整个 $M$ 里的位置统一起来。例如在三维，把 $L$ 看成一条圆，模型是 $J^1S^1$ 零截面附近；这不意味着任意两条这样的曲线在环境流形中都是同一个结。

## 5.4 一阶喷流图的平移

模型上的高度平移可以随底点变，但那样必须同时调整斜率。给定 $f\in C^\infty(L)$，令
$$
T_f(q,p,z)=(q,p+df_q,z+f(q)).
\tag{5.8}
$$
它的逆为 $T_{-f}$，且
$$
T_f^*\beta_0=d(z+f)-(\theta+\pi^*df)=\beta_0.
$$
所以它严格保持模型形式，把零截面移到 $j^1f$。路径 $T_{sf}$ 的接触 Hamilton 函数为从底面拉回的 $f$：生成元是竖直余切平移 $df$ 加高度速度 $f$，其 $\beta_0$ 值恰为 $f$。若 $L$ 紧，$f$ 与 $df$ 足够小，则这条路径作用在零截面上的像都位于定理 5.4 的模型邻域；经 $\Psi$ 得到原环境中的一族近邻 Legendrian 子流形。

反过来，在模型邻域中，只要近邻 Legendrian 的底点投影是微分同胚，它便是某个唯一函数的 $j^1f$。维数条件不能替代投影可逆的条件：第二章的尖点正是底点投影可能失去秩的例子。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1。** 对 $S^1=\mathbb R/2\pi\mathbb Z$，设 $\eta=(c+a\cos q)\,dq$，其中 $a,c$ 为实数。找出何时存在周期光滑函数 $h$，使 $(q,\eta_q,h(q))$ 是 Legendrian；若存在，写出全部 $h$。再解释为什么每条真开弧上都有局部高度。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2。** 在 $J^1\mathbb R^2$ 中令 $f(x,y)=x^2+xy+y^2$，$h(x,y)=x^2+y^2+x+2$。求从 $j^1f$ 到 $j^1h$ 的所有正时间 Reeb 弦，判断两张图是否相交，并证明它们投影到 $T^*\mathbb R^2$ 后在相交点横截。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3。** 在 $\mathbb R^4_{x_1,x_2,p_1,p_2}$ 上取 $\omega=dx_1\wedge dp_1+dx_2\wedge dp_2$ 和 $V=\operatorname{span}(\partial_{x_1},\partial_{x_2})$。若初始补空间由 $e_1=\partial_{p_1}+a\partial_{x_2}$、$e_2=\partial_{p_2}$ 张成，按引理 5.3 求修正后的 $c_1,c_2$，直接验证混合配对与各向同性。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4。** 在 $\mathbb R^3_{x,p,z}$ 上令 $\beta_s=dz-(p+s z)\,dx$，$0\le s\le1$。验证它们均为接触形式且 $x$ 轴是公共 Legendrian。解 (5.7) 得到 $Y_s$，写出它的流，并查明这次得到的正比例因子是否恒为 $1$。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5。** 对底面微分同胚 $\psi:L\to L$，令 $\widehat\psi(q,p,z)=(\psi(q),p\circ(d\psi_q)^{-1},z)$。证明 $\widehat\psi$ 严格保 $\beta_0$，求 $\widehat\psi(j^1f)$，并给出 $\widehat\psi\circ T_f\circ\widehat\psi^{-1}$。用这三个结果说明换底坐标不会改变喷流图的几何意义。

</div>
