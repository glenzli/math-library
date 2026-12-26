# 习题解答

## 第一章

<div data-mb-solution="plc-01-ex01-answer" data-mb-for="plc-01-ex01">

**解 1.1。** 令 $S$ 为对角矩阵。被反向的支路取对角元 $-1$，其余取 $+1$。于是 $S^{\mathsf T}=S$、$S^2=I$，且 $D'=DS$。支路压降变为 $(D')^{\mathsf T}v=SD^{\mathsf T}v=Sd$。由于电导矩阵 $K$ 对角，$i'=KSd=Si$，所以 $D'i'=DS(Si)=Di$。结点方程因此保持原样。外部功率仍为 $v^{\mathsf T}j$，也可以从支路功率核对 $(Sd)^{\mathsf T}(Si)=d^{\mathsf T}i$。

</div>

<div data-mb-solution="plc-01-ex02-answer" data-mb-for="plc-01-ex02">

**解 1.2。** 代入所给单位，待求电势满足 $2(u-1)+3u=1$，所以 $u=3/5\,\mathrm V$。沿 $p\to u$ 流过 $2(1-3/5)=4/5\,\mathrm A$，沿 $u\to0$ 流过 $3(3/5)=9/5\,\mathrm A$。因此 $j_p=4/5\,\mathrm A$、$j_0=-9/5\,\mathrm A$。与 $j_u=1\,\mathrm A$ 相加为零。外部给出的功率为 $1(4/5)+(3/5)1=7/5\,\mathrm W$，耗散为 $2(2/5)^2+3(3/5)^2=7/5\,\mathrm W$。

</div>

<div data-mb-solution="plc-01-ex03-answer" data-mb-for="plc-01-ex03">

**解 1.3。** 从 $p$ 到 $0$ 的电流为 $1\,\mathrm A$，所以 $v_p=1/2\,\mathrm V$。从 $a$ 到 $c$ 的电流为 $2\,\mathrm A$，故 $v_a-v_c=2\,\mathrm V$。全部电势形如 $v_a=(b+1)\,\mathrm V$、$v_c=(b-1)\,\mathrm V$，其中 $b\in\mathbb R$，两支路电流与 $b$ 无关。若规定 $v_a+v_c=0$，则 $b=0$，两电势为 $1\,\mathrm V$ 与 $-1\,\mathrm V$。将 $j_c$ 改为 $-1\,\mathrm A$ 后，浮动分量注入之和变为 $1\,\mathrm A$，违反相容性条件，因而没有解。

</div>

<div data-mb-solution="plc-01-ex04-answer" data-mb-for="plc-01-ex04">

**解 1.4。** 给 $u$ 增加 $h\in\mathbb R^I$，将 $h$ 在 $B$ 上补零后展开二次项。由于 $G$ 对称，得到

$$
J(u+h)-J(u)=h^{\mathsf T}(G_{II}u+G_{IB}b-j_I)+\tfrac12 h^{\mathsf T}G_{II}h.
$$

若 $u$ 满足结点方程，线性项为零，二次项非负，故 $u$ 为极小点。若 $u$ 为极小点，将 $h$ 换成 $\varepsilon h$，随着 $\varepsilon$ 从正负两侧趋零，一次项必须消失，否则某一侧会减小函数值。由于这对所有 $h$ 成立，于是 $G_{II}u+G_{IB}b-j_I=0$。

若某浮动分量总注入非零，取其指示方向 $h$。它属于 $\ker G_{II}$，且与 $G_{IB}b$ 正交。沿 $u+\varepsilon h$ 的增量恰为 $-\varepsilon h^{\mathsf T}j_I$。选合适趋向的 $\varepsilon$ 即使 $J$ 趋向负无穷。

</div>

<div data-mb-solution="plc-01-ex05-answer" data-mb-for="plc-01-ex05">

**解 1.5。** 对任意 $g>0$，方程 $gu=J$ 给 $u=J/g$，耗散为 $gu^2=J^2/g$。当 $J\ne0$ 且 $g$ 从正值趋零，电势的绝对值和耗散都趋于无穷。$J=0$ 时，只要 $g>0$，电势和耗散都等于零。移去该支路后，结点方程是 $0=J$。若 $J=0$，任何电势都满足它，耗散为零。若 $J\ne0$，没有支路承接净注入，因此无解。

</div>

## 第二章

<div data-mb-solution="plc-02-ex01-answer" data-mb-for="plc-02-ex01">

**解 2.1。** 此时 $G=\begin{pmatrix}3&-2\\-2&3\end{pmatrix}\mathrm S$。交换两个坐标时，共同向量保持不变，差异向量变号。直接将两向量代入 $C^{-1}G$，得到共同方向速率 $1\,\mathrm s^{-1}$、差异方向速率 $5\,\mathrm s^{-1}$。初态在这两条方向上各有一半。令 $\theta=t/(1\,\mathrm s)$，得到

$$
v(t)=\frac12\begin{pmatrix}e^{-\theta}+e^{-5\theta}\\e^{-\theta}-e^{-5\theta}\end{pmatrix}\mathrm V.
$$

初始电阻耗散是 $v(0)^{\mathsf T}Gv(0)=3\,\mathrm W$。其中从第一结点流向参考点的支路耗散 $1\,\mathrm W$，结点间支路耗散 $2\,\mathrm W$，第二结点的对地支路耗散为零。

</div>

<div data-mb-solution="plc-02-ex02-answer" data-mb-for="plc-02-ex02">

**解 2.2。** 将 $G$ 的第二行与第二列分别用因子 $1/2$ 缩放，在所给 SI 单位下得到

$$
M=\begin{pmatrix}3&-1\\-1&3/4\end{pmatrix}\mathrm s^{-1}.
$$

数值矩阵的迹为 $15/4$，行列式为 $5/4$。二次特征方程给出 $\lambda_\pm=\frac{15\pm\sqrt{145}}{8}\,\mathrm s^{-1}$，两者都正。$C$ 最大与最小特征值之比为 $4$，故由 $C$ 范数换回欧氏范数时最多乘二。对零输入、任意 $t\ge s\ge0$，有

$$
|v(t)|\le2\,e^{-\lambda_-(t-s)}|v(s)|.
$$

</div>

<div data-mb-solution="plc-02-ex03-answer" data-mb-for="plc-02-ex03">

**解 2.3。** 令 $\theta=t/(1\,\mathrm s)$，并以 V 为单位取均值 $m=(v_1+v_2)/2$ 与差值 $d=v_1-v_2$ 的数值。将两条结点方程相加和相减，在所给 SI 单位下有 $m'=(j_1+j_2)/2$、$d'+2d=j_1-j_2$，其中 $j_1,j_2$ 为以 A 计的数值。

注入 $(1,0)$ 时，$m=\theta/2$，$d=(1-e^{-2\theta})/2$。差值有极限，但两电势的共同部分随时间增长，所以电势不收敛。注入 $(1,-1)$ 时，$m=0$，$d=1-e^{-2\theta}$。由 $v_1=m+d/2$、$v_2=m-d/2$ 的数值关系，两个电势分别趋于 $1/2\,\mathrm V$ 与 $-1/2\,\mathrm V$。第二种驱动的净注入为零，因此不会驱动共同电势。

</div>

<div data-mb-solution="plc-02-ex04-answer" data-mb-for="plc-02-ex04">

**解 2.4。** 将两条方程相加，电容项抵消，得 $g(v_1+v_2)=0$。因为 $g>0$，每个可微解都必须满足 $v_1+v_2=0$，初值也须满足。写 $v=(x,-x)^{\mathsf T}$，第一行化为 $2c\dot x+gx=0$，第二行是它的相反式。初始 $(a,-a)^{\mathsf T}$ 的解为

$$
v(t)=(a,-a)^{\mathsf T}e^{-gt/(2c)}.
$$

它连续可微并满足两条方程。若初值为 $(a,a)^{\mathsf T}$ 且 $a\ne0$，它不符合约束，因而没有连续可微解。

</div>

<div data-mb-solution="plc-02-ex05-answer" data-mb-for="plc-02-ex05">

**解 2.5。** 平衡电势为 $v_*=j_*/G=1\,\mathrm V$。令 $w=v-v_*$，则 $C\dot w+Gw=0$，且 $w(0)=-1\,\mathrm V$。写 $\theta=t/(2\,\mathrm s)$，实际电势为 $(1-e^{-\theta})\,\mathrm V$。真实储能是 $(1-e^{-\theta})^2\,\mathrm J$，从零增加到 $1\,\mathrm J$。二次量 $Cw^2/2=e^{-2\theta}\,\mathrm J$ 则从 $1\,\mathrm J$ 减小到零。一份描述电容实际储存的能量，另一份度量电压距新平衡的误差。

</div>

## 第三章

<div data-mb-solution="plc-03-ex01-answer" data-mb-for="plc-03-ex01">

**解 3.1。** 令 $S$ 在反转的支路上取对角元 $-1$，其余取 $+1$。方向变换给出 $D'_L=D_LS$、$i'=Si$、$u'=Su$，其中反向的支路电动势同样变号。于是 $D'_L i'=D_Li$，结点方程不变。$L,R$ 均与 $S$ 交换，所以

$$
L\dot i'+Ri'=S(L\dot i+Ri)=S D_L^{\mathsf T}v+S u=(D'_L)^{\mathsf T}v+u'.
$$

$S^{\mathsf T}LS=L$，因此电感储能保持原值。支路的输入功率 $(i')^{\mathsf T}u'=i^{\mathsf T}u$，电阻支路的耗散同样保持原值，结点注流端口未变动。

</div>

<div data-mb-solution="plc-03-ex02-answer" data-mb-for="plc-03-ex02">

**解 3.2。** $\tau=1\,\mathrm s$。三个电阻值对应的 $\zeta$ 分别是 $1/2,1,3/2$。在第一个情形，归一时间的根为 $(-1\pm\mathrm i\sqrt3)/2$，故物理特征根为 $(-1\pm\mathrm i\sqrt3)/(2\tau)$。第二个情形有二重根 $-1/\tau$，是临界阻尼。第三个情形的两个根为 $(-3\pm\sqrt5)/(2\tau)$，均为负实数，是过阻尼。

</div>

<div data-mb-solution="plc-03-ex03-answer" data-mb-for="plc-03-ex03">

**解 3.3。** 阻抗为 $Z(\mathrm i\omega)=r+\mathrm i(\ell\omega-1/(c\omega))$。在 $\omega=1\,\mathrm s^{-1}$ 时，两个电抗项抵消，$Z=2\,\Omega$。于是电流峰值为 $(1/5)/2=1/10\,\mathrm A$，周期平均输入功率为 $r(1/10)^2/2=1/100\,\mathrm W$。

在 $\omega=2\,\mathrm s^{-1}$ 时，$Z=(2+(3/2)\mathrm i)\,\Omega$，其模为 $5/2\,\Omega$。电流峰值为 $(1/5)/(5/2)=2/25\,\mathrm A$，平均输入功率为 $r(2/25)^2/2=4/625\,\mathrm W$。两个平均值都只由电阻耗散决定，电抗项改变的是给定电压下的支路电流。

</div>

<div data-mb-solution="plc-03-ex04-answer" data-mb-for="plc-03-ex04">

**解 3.4。** 将给定电压代入单回路方程，用 $q=cU_0Q$ 和 $\ell c=\tau^2$ 化为 $Q''+Q=\cos\theta$，初值 $Q(0)=Q'(0)=0$。函数 $Q(\theta)=\theta\sin\theta/2$ 满足方程及初值，所以由唯一性是所求解。换回实际量得

$$
q(t)=\frac{cU_0}{2}\theta\sin\theta,\qquad
 i(t)=\frac{cU_0}{2\tau}(\sin\theta+\theta\cos\theta).
$$

当 $\theta=2\pi m$、$m$ 为非负整数时，电流为 $(cU_0/\tau)\pi m$，其绝对值无界。因为 $r=0$，有 $\dot E=ui$，所以从零初态到任意时刻的净输入功恰等于当前储能。沿刚才的时刻，电感储能无界，表示驱动可以在长时间内不断向回路供能，仍符合端口无源性。

</div>

<div data-mb-solution="plc-03-ex05-answer" data-mb-for="plc-03-ex05">

**解 3.5。** 在 $s=\mathrm i\omega$ 检查齐次方程。命题 3.4 推导的实部恒等式仍成立，且第一项为零，所以 $\widehat v^*G\widehat v+\widehat i^*R\widehat i=0$。由 $G\succ0$ 知 $\widehat v=0$，第二行于是为 $(\mathrm i\omega L+R)\widehat i=0$。左乘 $\widehat i^*$ 并取虚部，得 $\omega\widehat i^*L\widehat i=0$。由于 $\omega\ne0$ 且 $L\succ0$，有 $\widehat i=0$。齐次解只有零，所以方阵可逆。

反例可取单结点加单支路，$C=1\,\mathrm F$、$L=1\,\mathrm H$、$G=R=0$、$D_L=-1$，频率为 $\omega=1\,\mathrm s^{-1}$。非零振幅 $\widehat v=1\,\mathrm V$、$\widehat i=\mathrm i\,\mathrm A$ 使第一行 $\mathrm i\omega C\widehat v-\widehat i$ 和第二行 $\mathrm i\omega L\widehat i+\widehat v$ 均为零。

</div>

## 第四章

<div data-mb-solution="plc-04-ex01-answer" data-mb-for="plc-04-ex01">

**解 4.1。** 结点矩阵为 $G=\begin{pmatrix}3&-1\\-1&2\end{pmatrix}\mathrm S$。它的数值行列式为 $5$，且 $B=I_2$，所以

$$
Z=G^{-1}=\frac15\begin{pmatrix}2&1\\1&3\end{pmatrix}\Omega.
$$

乘以 $i=(1,2)^{\mathsf T}\mathrm A$，得 $u=(4/5,7/5)^{\mathsf T}\mathrm V$。输入功率为 $1\cdot(4/5)+2\cdot(7/5)=18/5\,\mathrm W$。两个交叉阻抗都为 $1/5\,\Omega$。

</div>

<div data-mb-solution="plc-04-ex02-answer" data-mb-for="plc-04-ex02">

**解 4.2。** 方向反转对应 $S=\operatorname{diag}(1,-1)$。由于新列矩阵为 $BS$，得到

$$
Z'=S^{\mathsf T}ZS=\frac15\begin{pmatrix}2&-1\\-1&3\end{pmatrix}\Omega.
$$

新矩阵的两个交叉项相等。对任意实电流 $i$，$i^{\mathsf T}Z'i=(Si)^{\mathsf T}Z(Si)\ge0$，因为原来的 $Z=G^{-1}$ 正定，且 $S$ 只改变坐标方向。

</div>

<div data-mb-solution="plc-04-ex03-answer" data-mb-for="plc-04-ex03">

**解 4.3。** 令 $B=\begin{pmatrix}1&0&1\\0&1&-1\end{pmatrix}$。以 4.3 节的 $G^{-1}$ 代入，有

$$
Z=\frac13\begin{pmatrix}2&1&1\\1&2&-1\\1&-1&2\end{pmatrix}\Omega.
$$

由 $\ker Z=\ker B$，解 $i_1+i_3=0,\ i_2-i_3=0$ 得零空间为 $(1,-1,-1)^{\mathsf T}$ 的实倍数。这组电流在每个结点造成的各端口注流互相抵消，因而 $Bi=0$。由于 $G$ 正定，结点电势为零，所有端口电压也为零。

</div>

<div data-mb-solution="plc-04-ex04-answer" data-mb-for="plc-04-ex04">

**解 4.4。** 每个分量的结点方程都要求其正端的注流与流过唯一电阻的电流相等，因此其端口电势差为注流除以该电导。两处各自决定，没有交叉响应，故 $Z=\operatorname{diag}(1/2,1/3)\,\Omega$。跨分量的第三端口若有非零电流，则在一个分量注入净电流，在另一个抽出相同的净电流。前两个分量内端口各自的净注流均为零，无法补偿这两个不相容量。第三端口的电流只有取零才相容，所以三个电流不能自由指定。

</div>

<div data-mb-solution="plc-04-ex05-answer" data-mb-for="plc-04-ex05">

**解 4.5。** 令新电压读数为 $w=M^{\mathsf T}u$，则 $w^{\mathsf T}\eta=u^{\mathsf T}M\eta=u^{\mathsf T}i$，且 $w=M^{\mathsf T}ZM\eta$。新的端口列是 $BM$，定理 4.1 给出 $\ker(M^{\mathsf T}ZM)=\ker(BM)$。新阻抗对称半正定，因此正定当且仅当 $BM$ 无核，即列满秩。对两端口的例子，$M^{\mathsf T}ZM=(2+2-1-1)\Omega/3=2/3\,\Omega$。

</div>

## 第五章

<div data-mb-solution="plc-05-ex01-answer" data-mb-for="plc-05-ex01">

**解 5.1。** $H=\operatorname{diag}(1/2,1/4)\,\mathrm s$，所以两个时间常数分别为 $1/2\,\mathrm s$ 与 $1/4\,\mathrm s$。记 $\xi=s(1\,\mathrm s)$，直接求逆得

$$
Z(s)=\operatorname{diag}\!\left(\frac{1}{\xi+2},\frac{1/2}{\xi+4}\right)\Omega.
$$

在速率 $2\,\mathrm s^{-1}$ 处的留数矩阵是 $\operatorname{diag}(1,0)\,\Omega/\mathrm s$，在速率 $4\,\mathrm s^{-1}$ 处的是 $\operatorname{diag}(0,1/2)\,\Omega/\mathrm s$。直流阻抗为 $\operatorname{diag}(1/2,1/8)\,\Omega$，高频极限为零矩阵。

</div>

<div data-mb-solution="plc-05-ex02-answer" data-mb-for="plc-05-ex02">

**解 5.2。** $b$ 与共同方向正交，在差异方向的投影是 $b$ 自己，且 $b^{\mathsf T}b=2$。所以新的驱动点阻抗为 $2\Omega/(\xi+3)$，其中 $\xi=s(1\,\mathrm s)$。直流值是 $2/3\,\Omega$，共同模态对应的 $1\,\mathrm s^{-1}$ 从读数中消失。

</div>

<div data-mb-solution="plc-05-ex03-answer" data-mb-for="plc-05-ex03">

**解 5.3。** 写 $\vartheta=t/(1\,\mathrm s)$，并在代入所列单位后运算。第一结点满足 $\mathrm dv_1/\mathrm d\vartheta+v_1=1$，零初值给 $v_1=(1-e^{-\vartheta})\,\mathrm V$。第二结点没有导数项，直接有 $2v_2=4\vartheta$，即 $v_2=2\vartheta\,\mathrm V$。它在零时刻的值必须为零。如果指定它为 $1\,\mathrm V$，方程在正时间仍迫使 $v_2=2\vartheta\,\mathrm V$，其右极限为零，故没有满足该初值的连续轨迹。

</div>

<div data-mb-solution="plc-05-ex04-answer" data-mb-for="plc-05-ex04">

**解 5.4。** 两个标准化特征向量为 $(1,1)^{\mathsf T}/\sqrt2$ 和 $(1,-1)^{\mathsf T}/\sqrt2$，$w$ 在这两个方向上的系数分别为 $(1+\mathrm i)/\sqrt2$ 和 $(1-\mathrm i)/\sqrt2$，模平方均为 $1$。代入 $\xi=2\mathrm i$，得到

$$
\operatorname{Re}(w^*Z(s)w)=
\left(\frac{1}{1+2^2}+\frac{3}{3^2+2^2}\right)\Omega
=\frac{28}{65}\,\Omega.
$$

</div>

<div data-mb-solution="plc-05-ex05-answer" data-mb-for="plc-05-ex05">

**解 5.5。** $C=(2\,\mathrm s)G$，所以 $H=(2\,\mathrm s)I_2$。以 $\xi=s(1\,\mathrm s)$ 记频率数值，$Z(s)=\operatorname{diag}(1,1/4)\Omega/(1+2\xi)$。两条模态共享同一个分母，分子相加便得到一个简单极点 $s=-1/(2\,\mathrm s)$。留数矩阵为 $\operatorname{diag}(1/2,1/8)\,\Omega/\mathrm s$，两个对角元都非零，所以秩为 $2$。

</div>
