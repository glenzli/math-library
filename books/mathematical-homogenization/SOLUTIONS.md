# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 周期坐标为 $x+1/6$。杆内两个分点分别是 $x=1/6$ 和 $x=5/6$，对应周期坐标 $1/3$ 和 $1$。所以从左到右三段的长度是 $1/6,\,2/3,\,1/3$，系数是 $2,\,6,\,2$。因此
$$
R_{1,1/6}(7/6)=\frac{1/6}{2}+\frac{2/3}{6}+\frac{1/3}{2}
=\frac{13}{36}.
$$
由命题 1.3，$q=-36/13$。温度从左到右上升，三段斜率依次为 $18/13,\,6/13,\,18/13$。从端值 $u(0)=0$ 起逐段积分，得
$$
u(x)=
\begin{cases}
\dfrac{18}{13}x,&0\le x\le \dfrac16,\\[4pt]
\dfrac3{13}+\dfrac6{13}\left(x-\dfrac16\right),
&\dfrac16\le x\le \dfrac56,\\[4pt]
\dfrac7{13}+\dfrac{18}{13}\left(x-\dfrac56\right),
&\dfrac56\le x\le \dfrac76.
\end{cases}
$$
两分点的温度分别为 $3/13$ 和 $7/13$，右端温度为 $1$。按定义 1.4，有限区间的等效系数为 $(7/6)/(13/36)=42/13$。按定理 1.7，一个周期的调和平均是
$$
\left(\frac{1/3}{2}+\frac{2/3}{6}\right)^{-1}=\frac{18}{5}.
$$
本题的 $42/13$ 比 $18/5$ 小。整周期之后多出的 $1/6$ 单元落在系数较低的层里，提高了全段倒数的平均值。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 由定理 1.7 的整周期结论，
$$
H=\left(\sum_{i=1}^k\frac{p_i}{c_i}\right)^{-1}.
$$
调换层的次序只是重排求和项，不改变它们的和。令 $m=1/H$。展开 $Mm$，并用 $1=(\sum_i p_i)^2$，得到
$$
Mm-1
=\sum_{i<j}p_i p_j\left(\frac{c_i}{c_j}+\frac{c_j}{c_i}-2\right)
=\sum_{i<j}p_i p_j\frac{(c_i-c_j)^2}{c_i c_j}\ge0.
$$
由于 $m>0$，这等价于 $M\ge H$。等号成立当且仅当每一对正厚度层的系数都相等；零厚度层不受限制。若只有一层厚度为正，求和没有非零项，等号自然成立。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 记 $f=b-m$。由引理 1.6，$\int_\theta^{\theta+1}f(y)\,dy=0$。因此
$$
\frac{E(x)}{\varepsilon}
=\int_\theta^{\theta+r_x} f(y)\,dy
=-\int_{\theta+r_x}^{\theta+1} f(y)\,dy.
$$
由定理 1.7 的证明，$|f|\le D$。分别用两个积分区间的长度估计，再取较小者，就得 $|E(x)|\le\varepsilon D\min\{r_x,1-r_x\}$。

为选择相位，令 $G(t)=\int_0^t f(y)\,dy$，其中 $t<0$ 时取反向积分。积分界给出 $|G(t)-G(s)|\le D|t-s|$，故 $G$ 连续。引理 1.6 又给出 $G(t+1)-G(t)=0$。因此 $G$ 在 $[0,1]$ 上取得的最大值和最小值也是全实轴上的最大值和最小值。设它们分别在 $\theta_{\max}$ 和 $\theta_{\min}$ 取得。令 $r=r_L$，则
$$
G(\theta_{\max}+r)-G(\theta_{\max})\le0,\qquad
G(\theta_{\min}+r)-G(\theta_{\min})\ge0.
$$
由介值定理，连续函数 $\theta\mapsto G(\theta+r)-G(\theta)$ 在 $[0,1]$ 内至少有一个零点。取该点为相位，定理 1.7 的公式给出 $E(L)=0$，故 $R_{\varepsilon,\theta}(L)=Lm$。再由定义 1.4，$A_{\varepsilon,\theta}(L)=A_*$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 这里 $m=5/8$。令 $r=1/\varepsilon-\lfloor 1/\varepsilon\rfloor$。例 1.5 中，$b-m$ 在前半周期为 $3/8$，在后半周期为 $-3/8$，所以
$$
g(r)=\int_0^r(b(y)-m)\,dy
=\frac38
\begin{cases}
r,&0\le r\le 1/2,\\
1-r,&1/2\le r<1.
\end{cases}
$$
由定理 1.7，$R_{\varepsilon,0}(1)=m+\varepsilon g(r)$。于是按定义 1.4，
$$
\frac{A_{\varepsilon,0}(1)-A_*}{\varepsilon}
=-\frac{g(r)}{m\bigl(m+\varepsilon g(r)\bigr)}.
$$
因为 $0\le g(r)\le 3/16$，右侧始终介于 $-(3/16)/m^2=-12/25$ 与 $0$ 之间。反过来，对任何 $z\in[-12/25,0]$，都可以选 $r_0\in[0,1/2]$ 使 $-g(r_0)/m^2=z$，因为 $g$ 在该区间从 $0$ 线性增到 $3/16$。取 $\varepsilon_n=1/(n+r_0)$，它的倒数的小数部分恒为 $r_0$；代入上式便得到极限 $z$。因此全部子列极限恰为 $[-12/25,0]$。其中有非零值，所以误差不是 $o(\varepsilon)$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 因为 $L/\varepsilon=n$，由定理 1.7，等效系数恰为 $8/5$。按定义 1.4 和给定端温，通量也是 $8/5$。定义 1.2 的导热定律给出：每个周期的前半段上 $u_n'=-8/5$，后半段上 $u_n'=-2/5$。因此误差 $u_n(x)-(1-x)$ 的斜率依次为 $-3/5$ 和 $3/5$。

误差从左端的零出发，每个周期先下降 $(3/5)(1/(2n))$，再上升同样多，所以每个周期的末端又回到零。最大绝对误差出现在各周期的中点，等于 $3/(10n)$。另一方面，除去不影响积分的分点，$|u_n'+1|$ 恒等于 $3/5$，故
$$
\int_0^1 |u_n'(x)+1|\,dx=\frac35.
$$
两者不矛盾：计算温度差时，正负斜率误差在每个周期内相互抵消；先取斜率误差的绝对值再积分，就没有这种抵消了。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 该系数满足定理 2.4 的条件。两层的厚度占比分别为 $1/3$ 和 $2/3$，所以
$$
H=\left(\frac{1}{3}\frac12+\frac{2}{3}\frac18\right)^{-1}=4,
\qquad
M=\frac13\cdot 2+\frac23\cdot 8=6.
$$
因此 $A_{\mathrm{eff}}=\operatorname{diag}(4,6)$。

由式 (2.3)，第一层的温度梯度是 $(2,2)$，热通量是 $(-4,-4)$；第二层的温度梯度是 $(1/2,2)$，热通量是 $(-4,-16)$。界面两侧相同的是法向分量，即第一分量。取平均得
$$
\bar q_p=\frac13(-4,-4)+\frac23(-4,-16)=(-4,-12).
$$
若 $\bar q_p$ 是 $(1,2)$ 的倍数，第一分量会迫使倍数为 $-4$，但第二分量不是 $-8$。因此两者不共线。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 由定理 2.4，$M=fb+(1-f)c$，而 $1/H=f/b+(1-f)/c$。相乘得
$$
\begin{aligned}
\frac{M}{H}
&=f^2+(1-f)^2+f(1-f)\left(\frac bc+\frac cb\right)\\
&=1+f(1-f)\frac{(c-b)^2}{bc}.
\end{aligned}
$$
若 $b<c$，因 $f(1-f)=1/4-(f-1/2)^2$，最大值为 $(b+c)^2/(4bc)$，且只在 $f=1/2$ 达到。此时比值等于 $1$ 当且仅当 $f=0$ 或 $f=1$。若 $b=c$，则对每个 $f\in[0,1]$，比值都是 $1$，每个 $f$ 都达到最大值。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 由定理 2.4，$\bar q_p=-(Hp_1,Mp_2)$，且 $H,M>0$。第一次测得
$$
k_1=Hn_1^2+Mn_2^2.
$$
第二次须解 $(Hp_1,Mp_2)=n$，唯一解为 $p=(n_1/H,n_2/M)$。由于 $n$ 是单位向量，$n\cdot p=n_1^2/H+n_2^2/M>0$，故
$$
k_2=\left(\frac{n_1^2}{H}+\frac{n_2^2}{M}\right)^{-1}.
$$
利用 $n_1^2+n_2^2=1$ 展开乘积，
$$
\frac{k_1}{k_2}
=(Hn_1^2+Mn_2^2)\left(\frac{n_1^2}{H}+\frac{n_2^2}{M}\right)
=1+n_1^2n_2^2\frac{(M-H)^2}{HM}.
$$
因此 $k_1\ge k_2$。相等当且仅当 $n_1n_2=0$ 或 $H=M$。前者表示测量方向垂直或平行于层面；由命题 2.6，后者表示 $a$ 几乎处处为常数。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 设 $z=v-w_p$。展开平方，
$$
E_p(v)-E_p(w_p)
=2\int_Y a(x_1)(p+\nabla w_p)\cdot\nabla z\,dx
 +\int_Y a(x_1)|\nabla z|^2\,dx .
$$
第一项为零，因为 $z\in H^1_{\mathrm{per}}(Y)$，可以作式 (2.1) 的检验函数。余下的一项非负；若等于零，由 $a\ge\alpha>0$ 得 $\nabla z=0$ 几乎处处。与定理 2.4 的唯一性证明一样，$Y$ 连通且 $z$ 的均值为零，故 $z=0$。这证明了最小点的唯一性。

再以 $w_p$ 作式 (2.1) 的检验函数，得到
$$
E_p(w_p)
=p\cdot\int_Y a(x_1)(p+\nabla w_p)\,dx
=p\cdot A_{\mathrm{eff}}p.
$$
最后一步用了定义 2.2 的平均通量关系。由定理 2.4，
$$
E_p(0)-E_p(w_p)
=M(p_1^2+p_2^2)-(Hp_1^2+Mp_2^2)
=(M-H)p_1^2.
$$
所以 $v=0$ 达到最小值，当且仅当 $p_1=0$ 或 $H=M$。也就是说，沿层施加梯度（包括零梯度），或系数几乎处处为常数时，不需要温度起伏。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 假设存在所求的 $w_p$，写成 $w$。令
$$
B(t)=\int_0^1\partial_1 w(t,x_2)\,dx_2,\qquad
G(t)=a(t)(1+B(t)).
$$
由柯西–施瓦茨不等式和分次积分，$\int_0^1|B(t)|^2\,dt\le\int_Y|\partial_1 w|^2\,dx$，所以 $B\in L^2(0,1)$。引理 2.3 的第一式给出 $\int_0^1B(t)\,dt=0$。又因 $a\le 1$，$G$ 也属于 $L^2(0,1)$。

将 $\varphi(x)=\psi(x_1)$ 代入式 (2.1)，其中 $\psi$ 是任意光滑周期函数，得
$$
\int_0^1 G(t)\psi'(t)\,dt=0.
$$
每个零均值的光滑周期函数都有光滑周期原函数，因此 $G$ 与所有这类函数的乘积积分都为零。设 $C=\int_0^1G(t)\,dt$。用定理 2.4 证明中的稠密性事实，先用紧支集的光滑函数在 $L^2$ 中逼近 $G-C$，再减去各自的均值，就得到零均值的光滑周期逼近。取极限可得 $\int_0^1G(G-C)\,dt=0$。这个积分等于 $\int_0^1(G-C)^2\,dt$，故 $G=C$ 几乎处处。

于是 $1+B(t)=C/\sqrt t$ 几乎处处。两边积分，利用 $B$ 的零均值和 $\int_0^1t^{-1/2}\,dt=2$，得 $1=2C$。但 $1/(2\sqrt t)$ 的平方积分为 $\frac14\int_0^1t^{-1}\,dt=\infty$，与 $1+B\in L^2(0,1)$ 矛盾。因此，即使调和平均有限，缺少统一正下界时，定义 2.2 要求的胞解仍可能不存在。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 四条边的电阻和是 $9/4$。由命题 3.2，$H(a)=16/9$，电流为 $J=H(a)\xi=-16/9$，方向与编号增加的方向相反。各边的电势降为
$$
d=\left(-\frac{16}{9},-\frac89,-\frac89,-\frac49\right),
$$
其和为 $-4$。按定义 3.1 后的递推，从 $\phi_0=0$ 开始，用 $\phi_{i+1}=\phi_i+\xi-d_i$ 得到数组 $(0,7/9,6/9,5/9)$。减掉均值 $1/2$，得正确子
$$
\phi=\left(-\frac12,\frac5{18},\frac16,\frac1{18}\right).
$$
最小单胞能量为 $H(a)\xi^2=16/9$，并不随电流方向变号。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 有限链的每个内点仍只有一条边流入、一条边流出；和命题 3.2 中一样，Kirchhoff 条件使各边电流相同。把各边降 $J/a_i$ 相加得总降 $N\xi$，因此
$$
A_{N,p}^{-1}=\frac1N\sum_{i=p}^{p+N-1}a_i^{-1}.
$$
设 $m=\min_{0\le i<n}a_i^{-1}>0$、$M=\max_{0\le i<n}a_i^{-1}$，并记 $\rho=H(a)^{-1}$。写 $N=qn+r$，其中 $0\le r<n$。前 $qn$ 项组成 $q$ 个整胞，每胞的电阻和都是 $n\rho$，与起点无关。余下每一项偏离 $\rho$ 至多 $M-m$，故
$$
|A_{N,p}^{-1}-\rho|\le \frac{r(M-m)}N.
$$
两个待比较的电阻平均都不小于 $m$。取倒数后，
$$
|A_{N,p}-H(a)|
=\frac{|A_{N,p}^{-1}-\rho|}{A_{N,p}^{-1}\rho}
\le \frac{(n-1)(M-m)}{m^2N}.
$$
所以可取 $C=(n-1)(M-m)/m^2$，收敛对起点一致。若 $N$ 是 $n$ 的倍数，余项消失，对每个 $p$ 都有 $A_{N,p}=H(a)$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 定义 3.1 后的降量递推不使用电导严格为正，因此这里仍可在满足 $\sum_i d_i=n\xi$ 的数组中极小化。把总降全部放在任意一条零电导边上，就能达到零能量。反过来，能量中的每项都非负，因此达到零能量必须在所有正电导边上有 $d_i=0$。所以全部极小点的边降，恰好是正电导边上为零、零电导边上的降量之和为 $n\xi$ 的数组。后者有 $k$ 个实参数和一个独立的线性约束；降量与零均值数组之间的仿射对应给出维数 $k-1$。特别地，仅有一条断边时仍然唯一。

记 $S=\sum_{i:\,a_i>0} a_i^{-1}$，没有正电导边时令 $S=0$。替换零电导之后，所有边电导均为正。由命题 3.2，电流为 $n\xi/(k/\varepsilon+S)$。原来的零电导边现在各分到
$$
\frac{n\xi}{k+\varepsilon S}\ \longrightarrow\ \frac{n\xi}{k}.
$$
原来的正电导边分到的是电流除以其固定电导，趋于零。因此，这种替换在极限中选出了由断边平分总降的那个极小点。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 两支单独串联时，各自的边降由命题 3.2 的恒流计算给出。左端电势为 $n$，所以第 $r$ 支删档后的电势为
$$
\bar u_{r,j}=n-\sum_{i=0}^{j-1}\frac{H(a_r)}{a_{r,i}}.
$$
其中 $j=0$ 时求和为空。命题 3.7 的下界取等，当且仅当每个 $b_j>0$ 的内列都满足 $\bar u_{1,j}=\bar u_{2,j}$。事实上，若下界取等，则全梯子的极小点必须使两支的纵边功率分别达到各自的最小值，同时使横档项全为零。每支的极小电势是唯一的，因为命题 3.2 确定了各边降，而左端电势已固定。反过来，若上述内列等势条件满足，把两个删档解直接放回梯子，就能以零横档功率达到 $nK_-$。

若 $K=K_+$，命题 3.7 中焊合问题的极小点也是原梯子的极小点。该点同列等势，有限电导的横档上没有电流。用命题 3.6 的节点方程可知，每一支的电流各自恒定，因而各边降就是 $H(a_r)/a_{r,j}$。两支同列等势意味着每一步的降量都相同，于是
$$
\frac{a_{1,j}}{a_{2,j}}=\frac{H(a_1)}{H(a_2)}
\qquad (0\le j<n).
$$
这就证明了成比例的必要性。反之，若 $a_1=\lambda a_2$，其中 $\lambda>0$，由调和平均的公式可得 $H(a_1)=\lambda H(a_2)$，以及 $H(a_1+a_2)=(\lambda+1)H(a_2)$。此时 $K_-=K_+$，由命题 3.7 可知 $K$ 也等于这个值。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 命题 3.7 已给出单调性及 $K(t)\le K_+$，所以 $K(t)$ 有极限 $L\le K_+$。取 $\xi=1$，记命题 3.6 给出的唯一极小点为 $u^{(t)}$。总功率 $nK(t)$ 不超过 $nK_+$，每一项均非负。故对每个内列 $j$ 和 $t>0$，
$$
|u^{(t)}_{1,j}-u^{(t)}_{2,j}|^2\le \frac{nK_+}{t\beta_j}.
$$
同理，每条纵边的电势降绝对值不超过 $\sqrt{nK_+/a_{r,j}}$。从固定的左端电势 $n$ 出发，逐边相减可知所有节点电势一致有界。

取一列趋于无穷的 $t$。有限维空间中的有界序列有收敛子列，因此可以沿子列令 $u^{(t)}$ 收敛到一个电势 $u^* $。端点条件保留，而横档电势差的估计说明 $u^*$ 在每个内列都等势。故由命题 3.7 的焊合计算，$u^*$ 的纵边功率至少为 $nK_+$。另一方面，纵边功率是电势的连续函数，在子列上每一步都不超过总功率 $nK(t)$，所以极限中的纵边功率至多为 $nL$。因此 $K_+\le L$，结合已有上界，得到 $L=K_+$。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 对 $p=(p_1,p_2)$，将 $v=0$ 代入胞方程候选解。通量为 $(p_1a(y_2),p_2c(y_1))$。对光滑周期测试 $\varphi$，第一项和 $\partial_1\varphi$ 相乘后先积分 $y_1$，积分为零，因为 $a(y_2)$ 此时是常因子且两端值相同。第二项和 $\partial_2\varphi$ 相乘后先积分 $y_2$，亦为零。由于系数有界，通过周期光滑逼近可传到所有 $H^1_{\rm per}$ 测试函数。零修正本身有零均值，由定理 4.2 的唯一性，$\chi_p=0$。于是 $A_{\rm hom}p=\langle A\rangle p$ 对每个 $p$ 成立。

例如 $a(t)=2+\sin(2\pi t)$、$c(t)=3+\cos(2\pi t)$ 同时非恒定，满足正上下界，且有效矩阵为 $\operatorname{diag}(2,3)$。上界的取等要求试探通量守恒，不要求通量大小在横向处处相同。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 两矩阵对角元正，行列式都是 $2$，所以各自正定且共同满足有限的正上下界。代入例题 4.5：
$$
H=(1/9+2/3)^{-1}=\frac97,\qquad
B=\frac19-\frac23=-\frac59,\qquad
D=\frac13(1-1/3)+\frac23(3-1)=\frac{14}9 .
$$
据此
$$
A_{\rm hom}=\begin{pmatrix}9/7&-5/7\\-5/7&41/21\end{pmatrix},
$$
其中 $D+HB^2=14/9+25/63=41/21$。取 $p=(1,1)$，法向通量 $J=H(1+B)=4/7$。两层的第二梯度分量都为 $1$；第一梯度分量分别为 $(4/7-1)/3=-1/7$ 与 $(4/7+1)/1=11/7$。乘各层矩阵得
$$
\begin{array}{c|c|c}
 & p+\nabla\chi_p & q_p\\\hline
\text{前层} & (-1/7,1) & (4/7,6/7)\\
\text{后层} & (11/7,1) & (4/7,10/7).
\end{array}
$$
梯度的第一分量按厚度平均为 $(-1/7)/3+(11/7)(2/3)=1$，第二分量已恒为 $1$。法向通量在两侧都为 $4/7$；第二分量不同并不破坏弱守恒，其平均值是 $26/21$，与 $A_{\rm hom}p$ 一致。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 若 $A\le\widetilde A$ 在方向二次型的意义下成立，则对每个 $v\in\mathcal V$ 和每个 $p$，$A$ 的试探能量不大于 $\widetilde A$ 的试探能量。取各自的最小值，定理 4.2 即给 $p\cdot A_{\rm hom}p\le p\cdot \widetilde A_{\rm hom}p$。

一般情况下，记 $\chi_p$ 是 $A$ 的正确子，设 $g=p+\nabla\chi_p$。$A$ 的最小能量不超过零修正的能量，所以
$$
\lambda\langle |g|^2\rangle\le p\cdot A_{\rm hom}p
\le p\cdot\langle A\rangle p\le\Lambda|p|^2 .
$$
在 $\widetilde A$ 的变分问题中用同一个 $\chi_p$ 作试探，可得
$$
p\cdot(\widetilde A_{\rm hom}- A_{\rm hom})p
\le\langle g\cdot(\widetilde A-A)g\rangle
\le\delta(\Lambda/\lambda)|p|^2 .
$$
交换两种材料，得到相反方向的不等式。差矩阵对称，其算子范数等于单位向量上绝对二次型的最大值，故得到要求的范数界。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** $R$ 正交且将 $\mathbb Z^d$ 映成其自身。它把单位胞变为原胞的一个整数平移（忽略边界），故对周期可积函数，换元 $z=Ry$ 不改胞平均。给定 $p$，对系数 $A$ 先取 $\chi_{Rp}$，令 $\widetilde\chi_p(y)=\chi_{Rp}(Ry)$。光滑周期逼近在这一复合下仍是光滑周期逼近，且取平均得零。因此它属于 $\mathcal V$，并有
$$
p+\nabla_y\widetilde\chi_p(y)=R^{\mathsf T}(Rp+\nabla_z\chi_{Rp}(Ry)).
$$
乘 $\widetilde A$，得到试探通量 $R^{\mathsf T}q_{Rp}(Ry)$。令原胞中的测试函数为 $\varphi(R^{\mathsf T}z)$，换元后其与原通量的配对为零；转换回来即为新胞方程。故 $\widetilde\chi_p$ 是正确子。对通量取平均给 $R^{\mathsf T}A_{\rm hom}Rp$。

在二维令 $R$ 为逆时针直角旋转。若 $A(y)=a(y)I$ 且 $a(Ry)=a(y)$，则 $\widetilde A=A$。写 $A_{\rm hom}=\begin{pmatrix}u&v\\v&w\end{pmatrix}$，由刚证明的变换式，$A_{\rm hom}=R^{\mathsf T}A_{\rm hom}R=\begin{pmatrix}w&-v\\-v&u\end{pmatrix}$，从而 $u=w,v=0$。这证明了交换两轴且转过直角的材料对称性足以迫使有效响应各向同性。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 例题 4.5 给出 $A_{\rm hom}=\begin{pmatrix}8/3&1/3\\1/3&13/6\end{pmatrix}$，其行列式为 $17/3$，故
$$
p=A_{\rm hom}^{-1}(1,0)^{\mathsf T}=(13/34,-1/17)^{\mathsf T}.
$$
定理 4.4 的极小通量是 $q_p$，其第一分量为 $J=1$。由例题公式，第二分量在前半层为 $1/2+(3/2)(-1/17)=7/17$，在后半层为 $-1/4+(11/4)(-1/17)=-7/17$。这两个值恰好平均为零，固定的平均通量得以满足。最小值是 $\ell\cdot p=13/34$。

若直接取常通量 $(1,0)$，则各层的能量等于 $A^{-1}$ 的 $(1,1)$ 元。前半层的矩阵行列式为 $3$，该元是 $2/3$；后半层行列式为 $11$，该元是 $3/11$。所以常试探能量是 $(2/3+3/11)/2=31/66>13/34$。最优通量沿层的局部偏转可以正负抵消，因而降低能量而不改变目标平均方向。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 零均值给 $G(0)=G(1)=0$，所以该原函数可作连续的周期延拓，且在每个有限区间绝对连续，导数是 $g$ 几乎处处成立。用一维绝对连续函数的换元与分部积分，
$$
\int_0^1 g(x/\varepsilon)\varphi(x)\,\mathrm dx
=\varepsilon G(1/\varepsilon)\varphi(1)
-\varepsilon\int_0^1 G(x/\varepsilon)\varphi'(x)\,\mathrm dx.
$$
下端的边项因 $G(0)=0$ 消失。取绝对值并用 $\|G\|_\infty$ 控制两项，即得题设上界。若 $1/\varepsilon$ 是整数，上端的边项也消失，因此可以从右端括号里去掉 $|\varphi(1)|$。这个改进依赖切在整胞处，不是简单把上端测试值设为零。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 令 $b(y)=1/a(y)$，它在前半胞、后半胞分别为 $1$、$1/4$，$\bar b=\langle b\rangle=5/8$。微观方程是 $-\sigma_\varepsilon'=1$，故 $\sigma_\varepsilon=C_\varepsilon-x$、$u_\varepsilon'=(C_\varepsilon-x)b(x/\varepsilon)$。两端同为零给 $\int_0^1u_\varepsilon'=0$，所以
$$
C_\varepsilon=\frac{\int_0^1 x b(x/\varepsilon)\,\mathrm dx}{\int_0^1 b(x/\varepsilon)\,\mathrm dx}.
$$
当 $\varepsilon=1/N$ 时分母是 $\bar b$。将分子按 $x=(j+y)/N$（$j=0,\ldots,N-1$，$0<y<1$）分组，得
$$
\int_0^1 xb(x/\varepsilon)\,\mathrm dx
=\frac{N-1}{2N}\bar b+\frac1N\int_0^1 y b(y)\,\mathrm dy,\qquad
\int_0^1 y b(y)\,\mathrm dy=\frac18+\frac{3}{32}=\frac7{32}.
$$
因此 $C_\varepsilon=1/2-3\varepsilon/20$。有效系数在一维是 $1/\bar b$，可由定理 4.2 的常通量胞方程或定理 1.7 得到。宏观方程的解为 $u_0(x)=\bar b x(1-x)/2=5x(1-x)/16$。

相减得到
$$
u_\varepsilon'-u_0'
=(1/2-x)\bigl(b(x/\varepsilon)-\bar b\bigr)+(C_\varepsilon-1/2)b(x/\varepsilon).
$$
最后一项在 $L^2$ 中趋向零；第一项里的 $(b-\bar b)^2$ 在两种材料上均等于 $9/64$。因此第一项的范数平方恒为
$$
\frac9{64}\int_0^1(1/2-x)^2\,\mathrm dx=\frac9{64}\cdot\frac1{12}=\frac3{256}.
$$
用三角不等式，差的整体范数也趋于这个平方根，故所求极限成立。推论 5.4 比较的是带 $a(x/\varepsilon)$ 的微观总能量与带有效系数的宏观能量，不是两条梯度的无权范数之差；这里不强收敛并不违背它。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 对固定相位 $\theta$，将 $A,\chi_i,q_i$ 同时平移成各自的 $y\mapsto y+\theta$ 版本。全空间周期函数在任意单位胞平移上的积分相同，这是对每个坐标分割平移前后的区间并用周期性所得。故 $\chi_i(y+\theta)$ 仍为零均值，仍在 $H^1_{\rm per}$：可用平移的光滑周期逼近，且 $H^1$ 逼近误差按周期积分不变。将测试函数作反向平移，胞方程也保持，因而这是平移后材料的正确子。平均通量仍为 $A_{\rm hom}e_i$，所以有效矩阵不变。

对随 $\varepsilon$ 变化的相位，在引理 5.1 中把 $w(y)$ 替换成 $w(y+\theta_\varepsilon)$。每个完整小胞的平均仍相同，误差估计里 $\|w(\cdot+\theta_\varepsilon)-\langle w\rangle\|_{L^1(Y)}$ 与未平移时相同，覆盖 $\Omega$ 所用的 $L^2$ 界也因同样原因不依赖相位。因此得到对全部相位一致的配对极限。构造改成
$$
w_i^\varepsilon(x)=x_i+\varepsilon\chi_i(x/\varepsilon+\theta_\varepsilon)
$$
时，后一项由一致的 $L^2$ 界仍趋于零；对应的快速通量经平移和缩放仍无散，且由一致的周期平均仍弱收敛到 $A_{\rm hom}e_i$。这些正是定理 5.3 比较两种写法时使用的极限。微观方程是同样的正定界，命题 5.2 的紧性不变；故全族收敛结论对任意相位选择都成立，无需抽取相位收敛的子列。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 用 $\widetilde u_\varepsilon$ 测试 $u_\varepsilon$ 的微观弱方程，再用 $A_\varepsilon$ 对称，可把题设左式写成 $\int_\Omega f\widetilde u_\varepsilon$。由定理 5.3，$\widetilde u_\varepsilon$ 在 $L^2$ 强收敛到 $\widetilde u_0$，故该积分趋于 $\int_\Omega f\widetilde u_0$。在 $u_0$ 的宏观弱方程里用 $\widetilde u_0$ 作测试，即为要求的右式。

也可用极化。$u_\varepsilon\pm\widetilde u_\varepsilon$ 是热源 $f\pm\widetilde f$ 的解，宏观解同样线性叠加。由 $A_\varepsilon$ 对称，
$$
4\int_\Omega\nabla u_\varepsilon\cdot A_\varepsilon\nabla\widetilde u_\varepsilon
=\int_\Omega\nabla(u_\varepsilon+\widetilde u_\varepsilon)\cdot A_\varepsilon\nabla(u_\varepsilon+\widetilde u_\varepsilon)
-\int_\Omega\nabla(u_\varepsilon-\widetilde u_\varepsilon)\cdot A_\varepsilon\nabla(u_\varepsilon-\widetilde u_\varepsilon).
$$
对两个平方能量分别用推论 5.4，再用宏观矩阵的对称性反向极化，也得到同一个混合极限。两种做法都没有对微观的两个梯度直接取弱极限后相乘。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 记 $p_i(x)=\partial_i u_0(x)$，设 $H_0^\varphi=\int_\Omega\varphi\,\nabla u_0\cdot A_{\rm hom}\nabla u_0$。展开加权误差能量：
$$
\int_\Omega\varphi(\nabla u_\varepsilon-G_\varepsilon)\cdot A_\varepsilon(\nabla u_\varepsilon-G_\varepsilon)
=L_\varepsilon-2M_\varepsilon+N_\varepsilon,
$$
其中 $L_\varepsilon=\int_\Omega\varphi\,\nabla u_\varepsilon\cdot A_\varepsilon\nabla u_\varepsilon$，$M_\varepsilon=\int_\Omega\varphi\,\sigma_\varepsilon\cdot G_\varepsilon$，$N_\varepsilon=\int_\Omega\varphi\,G_\varepsilon\cdot A_\varepsilon G_\varepsilon$。各项在 $\varphi$ 的紧支撑上可积。推论 5.4 给 $L_\varepsilon\to H_0^\varphi$。

对交叉项，用 $\nabla w_i^\varepsilon=e_i+\nabla_y\chi_i(x/\varepsilon)$，得 $M_\varepsilon=\sum_i\int_\Omega (\varphi p_i)\sigma_\varepsilon\cdot\nabla w_i^\varepsilon$。因为 $u_0$ 内部光滑，$\varphi p_i$ 是合法的光滑紧支撑测试函数；定理 5.3 证明中 $I_\varepsilon$ 的极限用于每项，给出
$$
M_\varepsilon\to \sum_i\int_\Omega\varphi p_i(A_{\rm hom}\nabla u_0)\cdot e_i=H_0^\varphi .
$$
最后，对每个 $i,j$，令
$$
g_{ij}(y)=(e_i+\nabla\chi_i(y))\cdot A(y)(e_j+\nabla\chi_j(y)).
$$
由 $A$ 有界、两个梯度均在 $L^2$，它是周期 $L^1$ 函数。定理 4.2 给 $\langle g_{ij}\rangle=e_i\cdot A_{\rm hom}e_j$。在 $N_\varepsilon=\sum_{i,j}\int_\Omega\varphi p_i p_j\, g_{ij}(x/\varepsilon)$ 使用引理 5.1 的紧支撑测试结论，得 $N_\varepsilon\to H_0^\varphi$。故加权误差能量趋向 $H_0^\varphi-2H_0^\varphi+H_0^\varphi=0$。因为 $\varphi\ge0$，椭圆下界将所求的积分乘 $\lambda$ 之后界在此加权误差能量之下；所以所求极限为零。这只证明保留胞内振荡后的局部强逼近，无修正梯度并没有这样的结论。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 格内写 $x=(k+s)/N$，其中 $0<s<1$，则 $(\mathcal U_Nv)(x,y)=(k+y)/N$，差为 $(y-s)/N$。逐格换元、相加，
$$
\|\mathcal U_Nv-v(x)\|_2^2
=\frac1{N^2}\int_0^1\int_0^1(y-s)^2\,\mathrm dy\,\mathrm ds
=\frac1{6N^2}.
$$
格平均为 $(k+1/2)/N$，另一个平方误差为 $N^{-2}\int_0^1(s-1/2)^2\,\mathrm ds=1/(12N^2)$。事实上 $\int_Y\mathcal U_Nv(x,y)\,\mathrm dy=E_Nv(x)$，所以 $\mathcal U_Nv-E_Nv$ 与任何只依赖 $x$ 的平方可积函数正交。将展开误差分成这一项与 $E_Nv-v(x)$。首项平方范数同为 $1/(12N^2)$，二者相加给 $1/(6N^2)$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 若 $x\in(k/N,(k+1)/N)$，展开的原始取样位置为 $(k+y)/N$，该位置的胞内坐标为 $y$，故取到 $1$ 当且仅当 $y<(k+y)/N$，即 $y<q_k=k/(N-1)$。两个指标函数平方差在 $y$ 上的积分为 $|q_k-x|$。点 $q_k$ 在第 $k$ 格的闭包内，距左右端分别为 $k/[N(N-1)]$ 与 $(N-1-k)/[N(N-1)]$。所以
$$
\|\mathcal U_Nv_N-V\|_2^2
=\frac12\sum_{k=0}^{N-1}\frac{k^2+(N-1-k)^2}{N^2(N-1)^2}
=\frac{2N-1}{6N(N-1)}\longrightarrow0.
$$
普通弱极限是 $\int_0^1 V(x,y)\,\mathrm dy=x$。展开强收敛与等距给 $\|v_N\|_2^2\to\|V\|_2^2=1/2$；而 $\|x\|_2^2=1/3$，故不可能在物理 $L^2$ 中强收敛到 $x$。实际上每个 $N\ge2$ 都有 $\|v_N\|_2^2=N^{-1}\sum_k q_k=1/2$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 写 $x\in C_{N,k}$，将 $(k+y)/N$ 代入后可去掉相位中的整周：
$$
\mathcal U_Ns_N(x,y)=\cos\bigl(2\pi(y+(k+y)/N)\bigr),\qquad
\mathcal U_Nr_N(x,y)=\cos(2\pi Ny).
$$
第一个与 $S(x,y)=\cos(2\pi(y+x))$ 的差至多 $2\pi/N$，故强收敛。第二个在所有固定胞内三角多项式上最终正交；与宏观因子相乘仍然如此，由张量测试稠密性和统一界推出弱收敛到零。它的平方范数恒为 $1/2$，故不强收敛。相加得 $\mathcal U_Nv_N\rightharpoonup S$，又有
$$
\lim_N\|\mathcal U_Nv_N-S\|_2^2
=\lim_N\|\mathcal U_Nr_N\|_2^2=\tfrac12,
$$
这里把剩余平方和交叉项用 $\mathcal U_Ns_N-S\to0$ 控制掉。$r_N$ 和自身的双尺度弱极限均为零，两者内积却恒为 $1/2$，故不能用两个弱极限的乘积代替。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 由命题 6.4，展开像为按 $x$ 小胞常值的子空间，正交投影是 $E_N^xF$，最优展开因此唯一，原函数也由等距嵌入唯一确定。对第 $k$ 格，投影为 $((k+1/2)/N)y$，故
$$
v(x)=\frac{k+1/2}{N}y_N(x),\qquad x\in C_{N,k}.
$$
最小平方误差是 $\|E_Nx-x\|_2^2\|y\|_2^2=(12N^2)^{-1}/3=1/(36N^2)$。投影强趋于 $F$，故定理 6.7 给物理弱极限 $\int_0^1xy\,\mathrm dy=x/2$。不能将最优展开反过来理解成任一 $L^2$ 代表都可沿对角直接读出：这里先投影使它在每格的 $x$ 上是常值，折回才是定义良好的。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 展开后两项分别为 $\sin(2\pi y)$ 和 $\sin(2\pi Ny)$，后者因三角多项式稠密和频率正交弱趋于零，故 $V=\sin(2\pi y)$。记 $\theta=2\pi y$。当 $N\ge3$，在权 $2+\cos\theta$ 下二者的交叉积分为零：常数权用 $\sin\theta$ 与 $\sin N\theta$ 正交，变权部分用 $\cos\theta\sin\theta=\tfrac12\sin2\theta$。两个平方的常数权积分各为 $1$，变权部分都为零，因为 $\sin^2(n\theta)=\frac12(1-\cos(2n\theta))$。所以能量左边为 $2$，右边是极限的能量 $1$，差为 $1$。

为了说明一致正性不能省，改用 $A(y)=\mathbf 1_{(0,1/2)}(y)$，取物理函数使展开为 $W_N(x,y)=\mathbf1_{(1/2,1)}(y)\sin(2\pi Ny)$，这可由折回得到，也可直接用对应的周期函数在 $y_N(x)$ 处取值。对任意乘积 $L^2$ 测试，先乘有界指标再用正弦的弱收敛知 $W_N\rightharpoonup0$。能量恒为零，与右侧下界相等；无权平方范数却恒为 $1/4$，故没有双尺度强收敛。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 记 $\theta=2\pi(y_1+y_2)$。向频率方向 $(1,1)$ 正交投影得到 $\tfrac32(1,1)$，其余为 $\tfrac12(1,-1)$，所以可写
$$
G=\nabla_y\!\left(\frac3{4\pi}\sin\theta\right)+D(y),
\qquad D(y)=\tfrac12(1,-1)\cos\theta.
$$
所写势的均值为零。$D$ 无散，因为 $(1,-1)$ 垂直于 $(1,1)$，且其平方范数为 $\tfrac12\int_Y\cos^2\theta=1/4$。用 $D$ 测试，任何周期梯度与 $D$ 的积分内积为零，由胞内无散性对光滑势分部积分，再用 $H^1$ 稠密性推广；但 $\int_Y G\cdot D=1/4$。所以该 $G$ 不是周期梯度，不可成为定理 7.1 的纯微观余项。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 设 $\theta_N(x)=2\pi N(x_1+2x_2)$，则
$$
\nabla u_N=\tfrac1N\nabla\varphi\cos\theta_N-2\pi\varphi(x)(1,2)\sin\theta_N.
$$
首项范数至多 $\|\nabla\varphi\|_2/N$；第二项展开后，慢变量因子变为 $\mathcal U_N\varphi\to\varphi(x)$，周期因子精确变为 $\sin(2\pi(y_1+2y_2))$。故展开强极限为 $-2\pi\varphi(x)(1,2)\sin(2\pi(y_1+2y_2))$。在 $y$ 上平均为零，所以物理梯度普通弱收敛至零。由等距与强极限，
$$
\lim_N\|\nabla u_N\|_2^2
=4\pi^2\cdot5\cdot\tfrac12\|\varphi\|_2^2=10\pi^2\|\varphi\|_2^2>0.
$$
函数本身的范数至多 $\|\varphi\|_2/N$；取导数时快相位产生 $N$，正好与此前的 $1/N$ 抵消，这解释了斜率能量为何仍留在微观尺度。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 给定方向 $p=(p_1,p_2)$，设胞内势为仅依赖 $y_1$ 的 $w$。令
$$
s=\langle1/a\rangle,\qquad r=\langle c/a\rangle,\qquad
t=\langle b-c^2/a\rangle .
$$
第一分量通量 $q_1$ 若为常数，则 $p_1+w'=(q_1-cp_2)/a$。周期要求 $w'$ 的均值是零，故 $p_1=sq_1-rp_2$，即 $q_1=(p_1+rp_2)/s$。这给出有界的零均值导数，积分后减掉势的均值即可得到合适的周期 $w$。第二分量是
$$
q_2=(c/a)q_1+(b-c^2/a)p_2.
$$
完整通量 $(q_1,q_2(y_1))$ 的胞内散度为零：第一分量常值，第二分量不依赖 $y_2$，对周期光滑测试分别沿两个坐标积分都没有边界项，之后用稠密性推广。由胞问题唯一性，$w$ 就是该方向的正确子。平均 $q_2$ 后得
$$
A_{\rm hom}=
\begin{pmatrix}1/s&r/s\\r/s&t+r^2/s\end{pmatrix}.
$$
题中 $s=1/3,\ r=1/6,\ t=13/6$，故矩阵为 $\left(\begin{smallmatrix}3&1/2\\1/2&9/4\end{smallmatrix}\right)$。方向 $(1,1)$ 的常值第一通量是 $7/2$，所以两个层内的校正梯度分别为 $(5/4,1)$ 与 $(3/4,1)$。其平均是 $(1,1)$，相应通量第二分量的平均是 $11/4$，与矩阵第二行乘方向的结果一致。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 调和平均为 $(\frac12(1/2+1/6))^{-1}=3$，单位通量方程给两个层内因子 $P=3/2,1/2$。因此 $\int_Y P=1$、$\int_Y P^2=5/4$、$\int_Y(P-1)^2=1/4$。展开后的 $R_N$ 是 $(E_Np)(x)P(y)$，故
$$
\|\mathcal U_NR_N-p(x)P(y)\|_2^2
=\|E_Np-p\|_2^2\|P\|_2^2
=\frac5{48N^2};
$$
这里格平均对 $p=x-1/2$ 的平方误差是练习 6.1 的 $1/(12N^2)$，减常数不改差。故 $R_N$ 的双尺度强极限是 $p(x)P(y)$，普通弱极限为 $p$。物理空间的 $p$ 展开强趋于 $p(x)$，展开等距给
$$
\lim_N\|R_N-p\|_2^2
=\|p\|_2^2\|P-1\|_2^2=\frac1{48}.
$$
强正确子要求微观梯度接近 $R_N$ 这类仍有胞内摆动的场，而不是直接强接近 $p$，因此这个正读数与它完全相容。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 弱收敛的热源列在 $L^2$ 中一致有界，所以命题 5.2 的一致能量界和紧性证明照用。宏观固定测试 $v$ 的右端 $\int f_Nv$ 由弱收敛趋于 $\int fv$；带 $N^{-1}$ 的微观测试范数趋于零，用 $\sup_N\|f_N\|_2<\infty$ 给其右端趋零。因此胞方程不变、宏观解由热源 $f$ 决定，定理 7.3 的结论仍成立。能量读数 $\int f_Nu_N$ 收敛到 $\int fu_0$，因为 $f_N$ 弱而 $u_N$ 强于 $L^2$。所以推论 7.4 的强展开结论仍成立，进一步推论 7.5 的格平均重构和未校正梯度的残差公式也不变。

对指定的振荡热源，记两微观解之差为 $z_N$，其弱方程右端是 $\sin(2\pi N x_1)$。取 $z_N$ 测试，并用 $\sin(2\pi N x_1)=-(2\pi N)^{-1}\partial_{x_1}\cos(2\pi N x_1)$，有
$$
\lambda\|\nabla z_N\|_2^2
\le\frac1{2\pi N}\int_\Omega\cos(2\pi N x_1)\partial_{x_1}z_N
\le\frac1{2\pi N\sqrt2}\|\nabla z_N\|_2 .
$$
分部积分对零边界 $H^1_0$ 由光滑紧支撑逼近成立，且单位立方体里余弦的 $L^2$ 范数是 $1/\sqrt2$。梯度为零时已满足估计，否则除以其范数，得 $\|\nabla z_N\|_2\le (2\pi N\sqrt2\,\lambda)^{-1}$。这是这个特定热源扰动带来的估计，不是对一般弱收敛热源声称同样的速率。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** 记 $s=y_1+y_2$，取 $\Phi_{211}=-\cos(2\pi s)/(2\pi)$、$\Phi_{121}=\cos(2\pi s)/(2\pi)$，其余为零。对第一列，第一个输出分量来自 $\partial_{y_2}\Phi_{211}=\sin(2\pi s)$，第二个来自 $\partial_{y_1}\Phi_{121}=-\sin(2\pi s)$；其他列的散度都是零。两个分量加起来的通常散度为 $2\pi\cos(2\pi s)-2\pi\cos(2\pi s)=0$。反对称意味着对角项恒为零，任意非零的非对角项还需要其负号配对，所以至少两个数组元非零。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** 直接沿 $x_1$ 分部积分，$\sin(2\pi x_2/\varepsilon)$ 不随 $x_1$ 变，故结果为 $-\int_\Omega\sin(2\pi x_2/\varepsilon)v$。另一方面，紧支撑测试不产生边界项，所以 (8.2) 中通量势的推导也可用于这个局部 $u$。唯一非零的 Hessian 分量是 $\partial_{x_1x_1}u=1$，于是反对称抵消之后只剩下
$$
-\varepsilon\int_\Omega\Phi_{121}^\varepsilon\,\partial_{x_2}v
=-\frac{\varepsilon}{2\pi}\int_\Omega\cos(2\pi x_2/\varepsilon)\,\partial_{x_2}v .
$$
沿 $x_2$ 分部积分，也给 $-\int_\Omega\sin(2\pi x_2/\varepsilon)v$。$\partial_{y_1}\Phi_{121}=0$ 并不使 $\Phi_{121}$ 在抵消后消失：它还要乘上宏观 Hessian。当只保留 $\Phi_{211}$ 时，二阶测试导数没有反对称配对，不能去掉。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 写 $v_d$ 为单位球体积。在 $0<t<1$ 时，条带是去掉半径 $1-t$ 的同心球，故 $\|1\|_{L^2(\Omega_t)}^2=v_d(1-(1-t)^d)$。梯度为零给 $\|1\|_{H^1(\Omega)}^2=v_d$，比值是 $\sqrt{1-(1-t)^d}$。因 $(1-(1-t)^d)/t\to d$，比值与 $\sqrt t$ 之商趋 $\sqrt d$；把分母换作 $t^\beta$ 且 $\beta>1/2$，商则发散。这里证明的是任意 $H^1$ 函数的条带不等式不能统一提升指数。方程的实际误差中还可能有额外抵消，甚至恒为零，例如 $A$ 本身为常系数时；故不能由此断定 (8.7) 在某个或所有介质中达到上界。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** 内部残差 (8.2) 不变。撤掉的项是 $\varepsilon(1-\eta_\delta)\sum_j\chi_j^\varepsilon\partial_{x_j}u_0$。由乘积法则，微观导数项的范数至多 $C\|\nabla u_0\|_{L^2(\Omega_{2\delta})}$，截断导数项至多 $C(\varepsilon/\delta)\|\nabla u_0\|_{L^2(\Omega_{2\delta})}$，宏观二阶导数项至多 $C\varepsilon\|D^2u_0\|_2$。由条带估计得到梯度范数界 $C(\sqrt\delta+\varepsilon/\sqrt\delta+\varepsilon)\|u_0\|_{H^2}$，用一致椭圆性测试截断误差即得到题设上界。对 $\delta>0$，$\sqrt\delta+\varepsilon/\sqrt\delta\ge2\sqrt\varepsilon$，等号当且仅当 $\delta=\varepsilon$；充分小的 $\varepsilon$ 使该选择落在条带估计的适用范围内。这只是优化了这个上界，不是对所有截断或实际误差的下界。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** $x\mapsto\chi_j(nx)$ 和 $A(nx)$ 都按单位正方格周期延拓，因为 $x$ 平移任一整数向量会让微观变量平移一个整数向量。于是 $\Psi_\varepsilon(u_0)$ 是环面上的 $H^1$ 函数，令 $Z_\varepsilon=\Psi_\varepsilon(u_0)-\int_Y\Psi_\varepsilon(u_0)$；减常数改变均值，不改变梯度。命题 8.3 的计算在环面上也成立：先取光滑周期测试，在相对的格面上边界项互相抵消，再取 $H^1$ 极限。用零均值误差 $e=u_\varepsilon-Z_\varepsilon$ 测试两个方程之差，得 $\lambda\|\nabla e\|_2^2\le C\varepsilon\|D^2u_0\|_2\|\nabla e\|_2$。环面上的零均值 Poincaré 不等式再给 $\|e\|_{H^1}\le C\varepsilon\|D^2u_0\|_2$。整数条件保证一般周期系数与正确子确实接合，无它不能自动使用环面分部积分。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解 9.1。** 令 $P'=b-\bar b$，取一个有界的周期原函数，例如将 $b-\bar b$ 从零积分到 $y$ 得到的原函数，因每周期积分为零而周期。对 $h\in C^1([0,1])$ 与 $0\le x\le1$，
$$
\left|\int_0^x h(t)(b(t/\varepsilon)-\bar b)\,\mathrm dt\right|
\le\varepsilon\|P\|_\infty\left(|h(x)|+|h(0)|+\int_0^x|h'(t)|\,\mathrm dt\right).
$$
根据同一通量积分，$c_\varepsilon=\int_0^1 t b(t/\varepsilon)\,\mathrm dt/\int_0^1 b(t/\varepsilon)\,\mathrm dt$。用 $h=t$ 和 $h=1$ 得分子为 $\bar b/2+O(\varepsilon)$、分母为 $\bar b+O(\varepsilon)$；分母还至少为 $\min b>0$，故 $c_\varepsilon=1/2+O(\varepsilon)$。再写
$$
u_\varepsilon(x)-\bar b\,x(1-x)/2
=(c_\varepsilon-1/2)\int_0^x b(t/\varepsilon)\,\mathrm dt
+\int_0^x(1/2-t)(b(t/\varepsilon)-\bar b)\,\mathrm dt .
$$
首项用 $\|b\|_\infty$、第二项用 $h=1/2-t$ 的原函数界，两个上界都与 $x$ 无关，且为 $O(\varepsilon)$。常数只需要依赖 $\min b,\|b\|_\infty,\|P\|_\infty$。这里 $u_0=\bar b\,x(1-x)/2$，因为宏观导率为 $1/\bar b$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解 9.2。** $k=2\pi n$ 时 $\int_0^1\cos(kx)\,\mathrm dx=\int_0^1\sin(kx)\,\mathrm dx=\int_0^1x\cos(kx)\,\mathrm dx=0$，末式用一次分部积分。由 (9.4)，平均为 $(\alpha/k)(c_\varepsilon-1/2)=-\alpha^2/k^2$。一阶项与常数测试后正负抵消；这与平方积分后没有符号抵消不同。记 $e_\varepsilon=u_\varepsilon-u_0$，$\alpha\ne0$ 时该函数非零（空间平均已经非零）。令 $g_\varepsilon=e_\varepsilon/\|e_\varepsilon\|_2$，则 $\|g_\varepsilon\|_2=1$，且 $\int_0^1 g_\varepsilon e_\varepsilon=\|e_\varepsilon\|_2$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解 9.3。** 令 $u=T_\varepsilon f$、$v=T_\varepsilon g$，二者均可作为测试函数。$\int gu=a_\varepsilon(v,u)=a_\varepsilon(u,v)=\int fv$，且 $\int fu=a_\varepsilon(u,u)\ge0$。对 $T_0$ 同理，所以 $S$ 对称。设 $q(h)=\int hSh$，实值条件下 $4\int vSu=q(u+v)-q(u-v)$。若 $\|u\|_2=\|v\|_2=1$，其绝对值至多
$$
D\varepsilon(\|u+v\|_2^2+\|u-v\|_2^2)=4D\varepsilon .
$$
最后一步是平行四边形恒等式。将任意非零 $u,v$ 分别归一化（零向量时无需估计），得到 $|\int vSu|\le D\varepsilon\|u\|_2\|v\|_2$。取 $v$ 在单位球上的上确界得 $\|Su\|_2\le D\varepsilon\|u\|_2$，所求不等式成立，未使用谱定理。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解 9.4。** 写 $\widetilde E_u=u_\varepsilon-\widetilde W_\varepsilon(u_0)$，$\widetilde R$ 为题中的残差。零边界给 $a_\varepsilon(\widetilde E_u,v)=-\widetilde R(u_0;v)$，故 (9.3) 对 $\widetilde E_u,\widetilde R$ 成立而保持原来的 $E_v$。以 $W_\varepsilon(v_0)$ 测试时，全域项乘全域梯度界，阶为 $\varepsilon^p$；条带项乘条带梯度界，阶为 $\varepsilon^{q+1/2}$。以 $E_v$ 测试时，定理 8.5 给全域梯度界 $O(\varepsilon^{1/2})\|v_0\|_{H^2}$，条带范数不超过它，所以两项分别为 $\varepsilon^{p+1/2}$、$\varepsilon^{q+1/2}$。四项都还乘 $\|u_0\|_{H^2}\|v_0\|_{H^2}$。对 $0<\varepsilon\le1$ 只需保留最小指数，再用 (9.1) 和对偶上确界得
$$
\|\widetilde E_u\|_2
\le C\varepsilon^{\min(p,q+1/2)}\|f\|_2 .
$$
加上近似和 $u_0$ 的 $L^2$ 差，最终指数是 $\min(p,q+1/2,r)$。这些指数描述由估计保证的上界，不应读作误差必有匹配下界。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解 9.5。** 仍写 $k=2\pi n$。完整周期内 $\int_0^1\cos(kx)=\int_0^1x\cos(kx)=0$，所以 $c_\varepsilon=1/2$，并有 $u_\varepsilon'-u_0'=\alpha(1/2-x)\cos(kx)$。平方后用 $\cos^2(kx)=(1+\cos(2kx))/2$，振荡项和固定多项式的积分由分部积分趋零，因此所求极限为 $\tfrac12\alpha^2\int_0^1(1/2-x)^2\,\mathrm dx=\alpha^2/24$。单位通量要求 $1+\chi'=b$，故零均值胞势为 $\chi(y)=\alpha\sin(2\pi y)/(2\pi)$。因为 $\sin(kx)$ 在两端为零，$\Psi_\varepsilon(u_0)$ 在两端也为零。其梯度为 $(1+(\chi')^\varepsilon)u_0'+\varepsilon\chi^\varepsilon u_0''=u_\varepsilon'-\varepsilon\chi^\varepsilon$。梯度差的范数正是 $\varepsilon|\alpha|/(2\pi\sqrt2)$，这和未校正梯度有非零极限形成对照（当 $\alpha\ne0$）。

</div>
