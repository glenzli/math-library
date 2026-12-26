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
