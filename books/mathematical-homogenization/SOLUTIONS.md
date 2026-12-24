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


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**10.1** 总热阻 $\int_0^2 b=1+1/4=5/4$，所以无源通量恒为 $5/(5/4)=4$。前段梯度 $bq=4$，后段梯度 $bq=1$。中点温度是 $0+4\cdot1=4$，后段再增加一度得到给定端温 $5$。这两个梯度不同，但材料界面的通量没有跳变。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**10.2** $b=1/2,F=x$，故 $c=(1/4)/(1/2)=1/2$。$q=1/2-x$，$u'=1/4-x/2$，积分给 $u=x(1-x)/4$。这个函数在两端为零，且 $-q'=1=f$。能量为 $\int_0^1 b q^2\,dx=\frac12\int_0^1(x-1/2)^2dx=1/24$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**10.3** 每个完整格上 $b_n-1$ 的积分为零。对任意区间，除了至多两个不完整格外都是完整格，故区间积分偏差绝对值不超过 $2\delta/n$。由有限阶梯函数逼近 $L^1$ 测试函数、且 $b_n$ 一致有界，得到弱星收敛。这里 $\int_0^1 b_n=1$，无源及端温差一给 $q_n=1$，故 $u_n'=b_n$ 且均匀趋于 $x$ 的是其原函数 $u_n$（选左端温为零时）。原函数的偏差甚至不超过 $\delta/(2n)$，但 $|u_n'-1|=\delta$ 几乎处处，因而 $\|u_n'-1\|_2=\delta$ 始终不变。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**10.4** 两个 $\int b$ 都为 $1$，无内源且端温同为零时都给 $c=0$。当 $f=1$ 时 $F=x$，$b^{(1)}$ 给 $c=\int_0^1 x\,dx=1/2$。$b^{(2)}$ 给
$$
c=\tfrac12\int_0^{1/2}x\,dx+\tfrac32\int_{1/2}^1x\,dx
=\tfrac1{16}+\tfrac9{16}=\tfrac58 .
$$
因为 $F(0)=0$，这些常数正是边界数学通量。总热阻只读出无源的梯度积分；有源时边界通量还受到热阻在不同位置的分布影响。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**10.5** 令 $\Delta=u_L-u_0\ne0$，则 $c_n=\Delta/\int b_n\to c=\Delta/\int b\ne0$，且 $u_n'=c_n b_n,\ u'=cb$。若 $b_n\to b$ 在 $L^2$ 中强收敛，由常数收敛和统一有界性，$u_n'\to u'$ 在 $L^2$ 强收敛。反过来，如果梯度强收敛，写
$$
b_n-b=\frac{u_n'-u'}{c_n}+\frac{c-c_n}{c_n}b.
$$
由于 $c_n$ 最终远离零且 $b\in L^2$，两项都趋零。所以倒数系数的强收敛正是充要条件。弱星测试只测积分，不要求 $\|b_n-b\|_2\to0$，习题 10.3 给了明确反例。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**11.1** 热阻率 $B$ 等概率取 $1,1/4$，所以 $\mu=5/8$，$\sigma^2=(3/8)^2=9/64$，有效导热率 $8/5$。式（11.3）的方差是 $(9/64)/(5/8)^4=576/625$，式（11.4）的偏差系数为 $(9/64)/(5/8)^3=72/125$。这些参数都从热阻的矩算出，而非由导热率的算术平均得到。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**11.2** 两层都取 $A=1$ 的概率 $1/4$，表观值 $1$；两层都取 $4$ 同样概率 $1/4$，表观值 $4$；各取一层的总概率 $1/2$，表观值 $8/5$。故期望 $1/4+1+(1/2)(8/5)=41/20$，比 $8/5$ 多 $9/20$。式（11.4）只说在 $n$ 大时怎样逼近极限；在两层时精确枚举更合适。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**11.3** 每份样本中所有层相同，因此任意 $n$ 的表观导热率就是那一次选出的 $A$，以等概率为 $1,4$，并没有趋于确定的 $8/5$。例如单位区间无源且端温差为一时，温度仍是固定直线，通量却等于 $A$，会随样本改变。此时层不独立，$\overline B_n=1/A$ 是同一个随机量，不能用独立同分布的强大数定律把它换为 $\mathbb E(1/A)$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**11.4** 原函数 $\int_0^x(b_{1/n}(s)-\mu)\,ds$ 在每层是线性的，绝对值在闭线段上的最大值必可在端点取到。第 $k$ 个端点的值为 $S_k/n$，故 $U_n=\max_{k\le n}|S_k|/n$。对增量 $Z_j=B_j-\mu$ 用最大不等式得
$$
\mathbb P(U_n\ge\delta)\le\min\!\left(1,\frac{\sigma^2}{n\delta^2}\right).
$$
具体地，按首次满足 $|S_k|\ge n\delta$ 的时刻划分事件；在每类事件上，未来增量 $S_n-S_k$ 独立于事件与 $S_k$ 且均值为零。因此该事件上的 $S_n^2$ 的期望积分不小于 $S_k^2$ 的期望积分，后者至少为 $n^2\delta^2$ 乘该事件概率。各首次事件求和，左边由 $\mathbb E S_n^2=n\sigma^2$ 控制，即得界。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**11.5** 前 $n$ 层的总长度为 $\sum_j L_j$，总热阻为 $\sum_j L_j/A_j$；将两者的比定义为表观系数。因 $A_j$ 有一致正下界，$L_j/A_j$ 可积；分别用强大数定律，且分母的平均极限为正，得到 $a_n^{\rm app}\to \mathbb E L_0/\mathbb E(L_0/A_0)$。题设两点例中 $\mathbb E L_0=2$，而每层 $L_j/A_j$ 都等于 $1$，故极限 $2$。若不计层宽，则数每层一样多，得到 $1/[(1+1/3)/2]=3/2$。实际通量使用的是按物理长度累计的热阻。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**12.1 解。** 在第 $j$ 个模态上，$S(t)$ 乘以 $e^{-t/\theta_j}$。由于 $\theta_j\le M$，其值不超过 $e^{-t/M}$，平方求和便给范数界。若 $t>0$ 且 $\theta_j=M$ 对某模态成立，取该单位模态得等号；若 $M$ 取为非零紧正算子的范数，其最大特征值就是 $M$。$S'(t)$ 在该模态的绝对倍率是 $\lambda_j e^{-t\lambda_j}$。对 $\lambda>0$ 求导是 $e^{-t\lambda}(1-t\lambda)$，连续变量的最大值在 $\lambda=1/t$ 处为 $1/(\mathrm e t)$。这只是对全部连续速率的上确界；对紧逆算子，它在正时要由某个 $\lambda_j=1/t$ 才能取等，因为较大特征速率的倍率趋于零。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**12.2 解。** 有
$$
X^2-Y^2=X(X-Y)+(X-Y)Y,\qquad
X^3-Y^3=X^2(X-Y)+X(X-Y)Y+(X-Y)Y^2 .
$$
按顺序展开中间项消掉，无需换置乘法。两个差范数分别至多 $2M\|X-Y\|$ 和 $3M^2\|X-Y\|$，所以 $\|p(X)-p(Y)\|\le(2M+9M^2)\|X-Y\|$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**12.3 解。** 只有第 $n$ 模态的倍率不同，故差范数等于 $e^{-nt}-e^{-2nt}$。设 $u=e^{-nt}\in(0,1]$，该式是 $u-u^2=1/4-(u-1/2)^2$，最大值为 $1/4$，在 $t=\log2/n$ 处达到。对于 $\tau\le t\le L$，其值至多 $e^{-nt}\le e^{-n\tau}$，随 $n\to\infty$ 一致趋零。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**12.4 解。** 设 $P_0$ 是第一坐标投影，$P_\alpha$ 是对 $(\cos\alpha,\sin\alpha)$ 张成直线的投影。差矩阵为
$$
P_\alpha-P_0=\begin{pmatrix}
-\sin^2\alpha&\sin\alpha\cos\alpha\\
\sin\alpha\cos\alpha&\sin^2\alpha
\end{pmatrix}.
$$
它的平方是 $\sin^2\alpha$ 乘恒等，故差范数为 $|\sin\alpha|$。由于 $T_\alpha=(I+P_\alpha)/2$，所以 $\|T_\alpha-T_0\|=|\sin\alpha|/2$。短时因子在该二分谱上是 $S_\alpha(t)=e^{-2t}I+(e^{-t}-e^{-2t})P_\alpha$，所以热半群差范数为 $(e^{-t}-e^{-2t})|\sin\alpha|$。这比较的是投影差，不需要两套投影交换。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**12.5 解。** 把解差写成 $S_\varepsilon(t)(f_\varepsilon-f)+(S_\varepsilon(t)-S_0(t))f$。第一项对所有时刻都不超过 $\|f_\varepsilon-f\|$，第二项在有限时域上由 (12.4) 一致趋零，因此整体也如此。弱收敛不足，因为在 $t=0$ 解差就是 $f_\varepsilon-f$。例如取 $f_\varepsilon=e_n$（让 $n\to\infty$）为一组标准正交单位向量、$f=0$。它弱收敛到零，而初始差范数恒为一；即便两种材料的算子完全相同也不能通过包含零时刻的一致范数检验。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**13.1 解。** 分两段积分得 $\int|\widehat{f'}|\le 2RP+2Q/R$，故 $C_f\le(RP+Q/R)/\pi$。取 $R=\sqrt{Q/P}$ 使两项相等，得到 $C_f\le2\sqrt{PQ}/\pi$。在 $\xi=0$，原指数差商的极限是 $X-Y$，这也可将 (13.2) 的右侧令 $\xi\to0$ 看出。它并不会把有界的低频傅里叶因子乘成不可积奇性，因此积分不需要删去零附近。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**13.2 解。** 对 $x>0$ 求导得 $k_t'(x)=1-(1+t/x)e^{-t/x}$。由 $e^z\ge1+z$（$z=t/x\ge0$）可知导数在 $[0,1]$ 内；当 $x\downarrow0$ 时，$0\le k_t(x)\le x$，所以它连续延到零点。将导数界积分即给所问差界。若两算子在同一组基上对角化，设稳态倍数分别为 $x_j,y_j$，则 $\|K_X(t)-K_Y(t)\|=\sup_j|k_t(x_j)-k_t(y_j)|\le\sup_j|x_j-y_j|=\|X-Y\|$，常数一足够。一般不交换的情况不宜把这个标量计算当作证明。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**13.3 解。** 矩阵乘法给 $XY=-YX$，且两者平方都是 $I$。将各自指数幂级数按奇偶拆开，得 $e^{i\xi X}=\cos\xi I+i\sin\xi X$、$e^{i\xi Y}=\cos\xi I+i\sin\xi Y$。因为 $(X-Y)^2=2I$，其范数为 $\sqrt2$，指数差恰为 $\sqrt2|\sin\xi|$。由 (13.2) 的上界是 $\sqrt2|\xi|$，它在 $\xi$ 接近零时正确到一阶，但大频率并不尖锐；例如 $\xi=\pi$ 的指数差为零。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**13.4 解。** 若 $\delta_\varepsilon=0$，两算子相同。否则对 $T_0$ 的谱作截断，对应正交投影记为 $P_{\le\rho},P_{>\rho}$。低块初态 $\|T_0^\alpha P_{\le\rho}f\|\le\rho^\alpha\|f\|$；热算子差范数至多一，故这一块的差不超过同一个量。高块可以写成 $T_0 g$，其中 $g=T_0^{\alpha-1}P_{>\rho}f$（把谱值不大于 $\rho$ 的部分置零），满足 $\|g\|\le\rho^{\alpha-1}\|f\|$。用命题 13.4 后的共同初态界，高块误差至多 $(2+C_w)\delta_\varepsilon\rho^{\alpha-1}\|f\|$。取 $\rho=\delta_\varepsilon$，两个量同阶，得到 $(3+C_w)\delta_\varepsilon^\alpha\|f\|$，对所有 $t\ge0$ 都成立。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**13.5 解。** 热源可以分解为 $b_0+\sum_{j=1}^N\mathbf 1_{\{t\ge t_j\}}\Delta b_j$。每项阶跃在开启前响应为零，开启后按从零初态开始的恒定源响应延迟相应时间；这是因为热方程线性且材料不随时间变化。故任一材料在 $t$ 的温度为
$$
u(t)=K(t)b_0+\sum_{j:\,t_j\le t}K(t-t_j)\Delta b_j .
$$
切换时由于 $K(0)=0$ 温度连续，方程在切换之间成立。用 (13.4) 对每项取差并应用三角不等式，得到
$$
\sup_{t\ge0}\|u_\varepsilon(t)-u_0(t)\|
\le C_w\delta_\varepsilon\Big(\|b_0\|+\sum_{j=1}^N\|\Delta b_j\|\Big).
$$
源改变越多，右边的总变化预算可能越大；延长保持同一热源的观测时长却不增加该预算。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** $b=0$，$\alpha=(1/4)\cdot1+(3/4)\cdot(1/4)=7/16$，故法向导率 $16/7$。切向直接平均是 $(1/4)\cdot1+(3/4)\cdot4=13/4$。两方向的区别来自法向通量为常数而切向梯度为常数。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** $\alpha=1/2,\beta=0$，两层都有 $C-b^2/a=3-1/2=5/2$。有效矩阵为 $\operatorname{diag}(2,5/2)$。对 $p=(0,p_{\mathrm T})$，$q_{\mathrm n}=0$，但正、负号层中的实际法向梯度由 $p_{\mathrm n}+\chi'=-b p_{\mathrm T}/a$ 给出，依次为 $-p_{\mathrm T}/2$ 与 $p_{\mathrm T}/2$。两层都有法向梯度，却各自没有法向净通量。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 切向分块此处为标量，且 $C-b^2/a=\det A/a=D/a$，故 $\Gamma=D\alpha$。所求行列式为 $\alpha^{-1}(\Gamma+\alpha^{-1}\beta^2)-\alpha^{-2}\beta^2=\Gamma/\alpha=D$。这与 $\beta$ 是否为零无关。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** $\alpha=1/2$、$\beta=(3/4)(1/2)+(1/4)(-1/2)=1/4$，$\Gamma=5/2$ 不变。故有效矩阵为 $\bigl(\begin{smallmatrix}2&1/2\\1/2&21/8\end{smallmatrix}\bigr)$。对 $(0,p_{\mathrm T})$，平均法向通量为 $p_{\mathrm T}/2$，只要切向梯度非零就出现这份耦合。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 在法切方向基中张量为 $\operatorname{diag}(a_{\mathrm h},a_{\mathrm a})$。换回原坐标就是 $a_{\mathrm h}nn^T+a_{\mathrm a}(I-nn^T)$；所给 $n$ 使两个对角项均为 $(a_{\mathrm h}+a_{\mathrm a})/2$、两个非对角项均为 $(a_{\mathrm h}-a_{\mathrm a})/2$。非对角项在这里反映主方向没有与坐标轴对齐。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** $j_1$ 只依赖 $y_2$、$j_2=0$，故散度为零。$Rj=(0,\cos(2\pi y_2))$，对应势为 $\eta(y)=\sin(2\pi y_2)/(2\pi)$，其均值为零。这个例子中没有常项，是因为原通量本身平均为零。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** $\det A=7$，所以 $A^\#=A/7$。其行列式是 $1/7$，再次对偶得到 $(A/7)/(1/7)=A$。一般从定义也能看出：逆矩阵作两次抵消，旋转作两次为 $-I$，最后的合同变换不改矩阵。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 若层法向为第一轴，法向调和均值为 $2/(1+1/9)=9/5$，切向算术均值为 $(1+9)/2=5$，所以 $A_{\rm hom}=\operatorname{diag}(9/5,5)$。它的行列式确为 $9$，符合换色对偶；但是四分之一转会把条纹的方向转到另一轴，不能用棋盘的旋转对称将两个主值认作相等。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 棋盘为 $\sqrt{2\cdot8}\,I=4I$。同份额条纹的法向均值 $2/(1/2+1/8)=16/5<4$，切向均值 $(2+8)/2=5>4$。三者的比较来自几何平均位于调和、算术平均之间；几种微结构并不具有相同有效张量。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 记第一种变换的矩阵为 $Q=\operatorname{diag}(-1,1)$。按 $Q$ 变换胞梯度、通量，系数既然不变就有 $Q A_{\rm hom}Q^T=A_{\rm hom}$；非对角元变号而等于自身，故为零。两轴互换同样使有效矩阵与其交换两个对角元的结果相同，所以两元相等。只有第一种镜像时不够，例如练习 15.3 可把条纹平移到关于该镜面对称，两个主导率依然不同。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** $p$ 在频率 $\pm(1,1)$ 上有分量，故把 $e_1$ 在这两处正交投影到 $(1,1)$ 的方向：
$$
\Gamma p=\tfrac12(e_1+e_2)\cos(2\pi(y_1+y_2)).
$$
$\|(e_1+e_2)/2\|^2=1/2$，而周期胞上的余弦平方平均为 $1/2$，故 $\|\Gamma p\|_2^2=1/4$。又 $\langle p\rangle=0$，所以对 $E=e_2,c=2$，(16.2) 为 $2-1/(2\cdot4)=15/8$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** $\chi_2$ 的非零频率都平行于 $e_1$，所以 $\Gamma(\chi_2 e_1)=(\chi_2-\theta_2)e_1$、$\Gamma(\chi_2e_j)=0$（$j\ne1$）。第一个投影的平方范数为 $\theta_1\theta_2$；优化下界的试探参数给 $a_1+\theta_2/(\Delta^{-1}+\theta_1/a_1)$，是调和平均。其余方向投影为零，下界是 $a_1+\theta_2\Delta$，即算术平均。准确性可直接核对：沿 $e_1$ 取 $\partial_1 u=a_{\mathrm{harm}}/a(y_1)-1$，这有零均值，得到周期正确子，通量恒等于 $a_{\mathrm{harm}}e_1$。沿切向 $e_j$ 取 $u=0$，通量 $a(y_1)e_j$ 的散度为零，平均就是算术材料导热率乘 $e_j$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 这里 $\theta_1=3/4,\Delta=4$，所以新下界是 $1+(1/4)/(1/4+1/4)=3/2$；新上界是 $5-(3/4)/(1/4-1/60)=25/14$。调和平均是 $[(3/4)+(1/4)/5]^{-1}=5/4$，算术平均是 $(3/4)+(1/4)5=2$。因此 $5/4<3/2\le\bar a_*\le25/14<2$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 当 $d=1$，在新下界中通分，
$$
a_1+\frac{\theta_2}{\Delta^{-1}+\theta_1/a_1}
=\frac{a_1a_2}{\theta_1a_2+\theta_2a_1}.
$$
在上界中，用 $\Delta^{-1}-\theta_2/a_2=(a_2-\theta_2\Delta)/(a_2\Delta)$ 通分同样得到这个调和平均。若 $d>1$ 且两相都出现，$\theta_1/(d a_1)<\theta_1/a_1$，所以下界分母严格缩小、增加项变大。另一方面 $0<\Delta^{-1}-\theta_2/(d a_2)<\Delta^{-1}$，上界减去的量严格超过 $\theta_1\Delta$，所以比 $a_2-\theta_1\Delta=\theta_1a_1+\theta_2a_2$ 更小。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 层法向为调和平均 $8/5$，沿层方向为算术平均 $5/2$；它们是张量的两个特征值。因此迹平均是 $(8/5+5/2)/2=41/20$，落在 $[13/7,28/13]$ 内。但 $8/5<13/7$、$5/2>28/13$，两者分别越过一条界，所以照搬同一对常数逐方向夹住能量是不成立的。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** $r^2=1/2,\kappa=3/5$，所以
$$
A=10/7,\quad B=-3/7,\quad C=4/7,\quad a_0=13/7.
$$
内表面有 $A+B/r^2=10/7-6/7=C$，通量对应的系数是壳侧 $1(A-B/r^2)=16/7$、芯侧 $4C=16/7$。外表面有 $A+B=1$，壳侧通量系数 $A-B=13/7=a_0$。因此匹配成立，背景系数恰是上一章二维等分数的下界。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** $\kappa=(1-4)/(1+4)=-3/5$，所以
$$
A=10/13,\quad B=3/13,\quad C=16/13,\quad a_0=28/13 .
$$
内表面的温度系数为 $A+B/r^2=C$，壳侧通量系数 $4(A-B/r^2)=16/13$，等于芯侧 $C$。外表面有 $A+B=1$、$4(A-B)=28/13$，仍匹配。这个值正是上一章上界；$B$ 变号是因为内外相反转了导热率差的符号，而 $r^d A$ 一直为正。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 核、壳内部通量 $q=a\nabla U_E$ 都无散度，且界面上的温度和法向通量连续。两区分别分部积分，内界面项相消，只留
$$
\int_{B_R}a|\nabla U_E|^2\,dx
=\int_{\partial B_R}U_E(q\cdot n)\,dS
=a_0\int_{\partial B_R}(E\cdot x)(E\cdot n)\,dS
=a_0|E|^2|B_R|.
$$
最后使用 $\operatorname{div}((E\cdot x)E)=|E|^2$。等式只把球内的总能量还原成边界读数。若核心和壳导热率不同且 $E\ne0$，均匀梯度 $E$ 将不能跨内界面匹配一般法向上的通量，实际梯度由 (17.1) 修正。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 每轮选中的小方块覆盖至少当前剩余面积的一半，每个圆盘占所在方块的比例为 $\pi/16$，所以一轮至少除去当前剩余面积的 $\pi/32$。由初始面积一，第 $j$ 轮结束后剩余不超过 $(1-\pi/32)^j$。后续正确子梯度全支撑在这个剩余集内，而且不同球不相交、每处梯度大小不超过 $C_0|E|$。故梯度之差的 $L^2$ 范数不超过
$$
C_0|E|\sqrt{(1-\pi/32)^j}=C_0|E|(1-\pi/32)^{j/2}.
$$
这是面积控制梯度误差的平方根规律，不要求已知某一单独球的半径。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 原来的系数 $a$ 在球外为 $a_0$，新的系数 $\tilde a$ 在球外为 $a_+\ge a_0$，球内相同，故由胞能量 (16.1) 对每个试探函数的比较，有 $E\cdot\widetilde A_*E\ge E\cdot A_*E=a_0|E|^2$。上界在新胞能量中使用旧正确子；其梯度在球外为零，故旧的总梯度在那里恰为 $E$。于是
$$
E\cdot\widetilde A_*E\le
a_0|E|^2+(a_+-a_0)\int_{\text{球外}}|E|^2
=[a_0+(a_+-a_0)\eta]|E|^2 .
$$
这对任意 $E$ 都成立，因此是所述的矩阵二次型界。它不用把有限填球近似误认为已经取等。

</div>


## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 此时通量为常量倍的 $\xi+\nabla\phi_\xi$，胞方程就是 $\phi_\xi$ 的周期齐次 Laplace 方程；平均零条件给 $\phi_\xi=0$、$g_\xi=0$。平均通量为 $a_0(1+\epsilon c)\xi$，故张量是 $a_0(1+\epsilon c)I$。在公式（18.1）里 $\Gamma(c\xi)=0$，所以 $W=0$，给同样的答案。$\|b\|_\infty=|c|$ 可以为正，但纹理的方差为零；常数改动只改变参考材料值，不需要梯度去适应任何空间起伏。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 非零频率为 $\pm(1,1)$，各有系数 $1/2$，故
$$
B_2=\frac12\frac{(1,1)^{\mathsf T}(1,1)}2
=\frac14\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$
$W\xi=bP_k\xi$，所以 $B_3$ 是 $\int b^3$ 乘同一投影；而单余弦的三次平均为零，故 $B_3=0$。取 $\xi=(1,-1)^{\mathsf T}$ 有 $P_k\xi=0$，由（18.1）它恰达到算术平均。另一主方向 $(1,1)^{\mathsf T}$ 投影非零，二阶修正特征值为 $1/2$，且（18.1）的严格正逆说明在每个允许的非零 $\epsilon$ 下，这一方向确实低于算术平均，而不只是形式系数为负。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 直接提取常数因子，得 $\widetilde a_0=a_0(1+\epsilon\bar b)$、$\widetilde\epsilon=\epsilon/(1+\epsilon\bar b)$。$\Gamma$ 抛弃常数，所以中心化前后的 $W$ 一样，$B_2$ 也一样。以未中心化的表示，二阶修正为 $-a_0\epsilon^2 B_2$；用中心化表示，它写成
$$
-\widetilde a_0\widetilde\epsilon^2 B_2
=-\frac{a_0\epsilon^2}{1+\epsilon\bar b}\,B_2
=-a_0\epsilon^2B_2+O(\epsilon^3).
$$
因 $\epsilon\to0$ 时两种表示都可作级数，所以二阶相同，三阶则要同时考虑这个分母的展开与中心化后的 $B_3$。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 代入（18.2），
$$
\|R_4\|\le \frac{(1/8)^4\cdot4}{1-(1/8)\cdot2}=\frac1{768}.
$$
三阶为零只说明 $W^*T W=0$，一般并不说明下一个系数 $W^*T^2W$ 为零。甚至 $W^*T^2W=(TW)^*(TW)$ 可以严格非零，尽管 $W^*TW$ 因改变符号而相消。若想得到五阶而不是四阶的余量，必须再利用一个额外的零系数或采用显式四阶校正。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 除了常数项，$b$ 的各频率都沿 $e_1$。于是 $W e_1=(b-\bar b)e_1$，其余方向的 $W e_j=0$。由（18.3），法向的 $B_2$ 为 $\int(b-\bar b)^2$，法向的 $B_3$ 为 $\int b(b-\bar b)^2$。将 $b=\bar b+(b-\bar b)$ 代入后一式，得到中心三阶矩与 $\bar b\operatorname{Var}(b)$ 之和。因此选择的参考导率若不吸收均值，三阶读数也混入均值与方差的乘积。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 两个非零频率是 $(1,1),(-1,-1)$ 各权 $1/4$；二者的方向二倍角皆给 $e^{2i\theta}=i$，所以 $M_2=i/2$，方差为 $1/2$。由（19.1），
$$
B_2=\frac14\begin{pmatrix}1&1\\1&1\end{pmatrix}
$$
两特征值为 $1/2$、$0$；零特征方向 $(1,-1)^{\mathsf T}$ 与纹理变化的频率方向垂直，没有二阶修正。其余一条主方向平行于 $(1,1)^{\mathsf T}$，修正最大。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 频率在两条坐标轴上各有两个，权均为 $1/4$，所以总方差为一。$x_1$ 轴的两项二倍角指数都为一，$x_2$ 轴的都为负一，因此 $M_2=0$，$B_2=I/2$。将纹理平移 $(1/2,1/2)$ 后，两项余弦都变号，故平移不变性给 $A_\epsilon^*=A_{-\epsilon}^*$。在小反差下的收敛展开为偶函数，特别没有 $\epsilon^3$ 项；这里无需逐项计算立方积。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 每个坐标取平移 $1/2$ 时，一次余弦变号、二次余弦不变，故再乘负号就从 $f_+$ 得 $f_-$，两个坐标同理。平移是周期胞的测度保持变换，故平移纹理不改有效张量。在导率表示中把 $b$ 换成 $-b$ 等价于把 $\epsilon$ 换成 $-\epsilon$，所以
$$
A_{-,\epsilon}^*=A_{+,-\epsilon}^*.
$$
上一章的 Neumann 级数在小反差开区间内绝对收敛。把它在 $\epsilon$ 与 $-\epsilon$ 的两值相减，每个偶次项精确抵消，一阶因均值零而消失，三阶给 $\tfrac32 a_0\epsilon^3 I$，剩下的奇次项从五阶开始且其尾和由几何级数界控制。因此差的余项可写 $O(\epsilon^5)$，但每一份张量自身的四阶项不必为零。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 每一正、负频率对的平方权各为 $1/4$，合起来给一项余弦乘 $1/2$；两条轴分别有一次与二次谐波。故共同函数为
$$
\mathcal C_{b_\pm}(y)=\tfrac12\bigl(\cos(2\pi y_1)+\cos(4\pi y_1)+
\cos(2\pi y_2)+\cos(4\pi y_2)\bigr).
$$
在零点各余弦为一，读数是二，恰为平均零材料的方差。其有效二阶矩阵是 $I$，迹也等于二；这说明相关函数与二阶量的吻合不需要读出二次谐波的正负号。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 两份无量纲有效标量的差为 $(3/2)\epsilon^3$ 加两份余项之差，所以从下方估计为
$$
\left(\frac32-\frac{64\epsilon}{1-4\epsilon}\right)\epsilon^3.
$$
在给定区间，$64\epsilon/(1-4\epsilon)\le (1/2)/(31/32)=16/31$。故两份有效标量之差至少为 $(61/62)\epsilon^3>0$，这里完全不需假设四阶项之间会额外抵消。若要比较真实导率值，还需乘上公共的 $a_0>0$。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

平行系数为 $\langle a\rangle=(1+4)/2=5/2$；法向系数为 $\langle a^{-1/2}\rangle^{-2}=(3/4)^{-2}=16/9$。当 $m=1$ 时，$J=a_\perp=16/9$，两层梯度由 $a t^2=J$ 分别得 $t_1=4/3$ 与 $t_2=2/3$。二者平均正好是一，且在系数四的层里梯度较小，但共同的通量仍为 $16/9$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

在纯法向问题中取试函数 $t\equiv m$，得到 $W(m,0)\le\langle a\rangle |m|^p/p$。若 $m\ne0$ 且取等，这个试函数就是严格凸问题的唯一最优梯度；它的通量 $a(y)|m|^{p-2}m$ 必依 (20.3) 在各层相同，故 $a$ 几乎处处为常量。反过来，$a$ 为常量时 $t=m$ 当然满足均值和恒通量条件，所以两种系数相同。$m=0$ 时能量总是零，不检验材料是否分层。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

$p=2$ 时 (20.3) 化为 $a(y)t(y)=J$，与平行分量无关。因此 $J=a_{\rm H}m$、$t=a_{\rm H}m/a(y)$。代入 (20.2) 得
$$
W(m,\xi')=\tfrac12 a_{\rm H}m^2+\tfrac12\langle a\rangle|\xi'|^2.
$$
平均通量的完整向量是 $(a_{\rm H}m,\langle a\rangle\xi')$。没有交叉项源于这里的层内材料是标量、范数平方可加；若换成一般各向异性矩阵，不应省略第十四章所处理的层向耦合项。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

切向长度 $s=2$，$p=3$，调和均值是 $a_{\rm H}=[(1+1/4)/2]^{-1}=8/5$。由 (20.5)，实际增量为 $(8/5)m^2+O(m^4)$。若把纯方向能量直接相加，增量反而会被算成 $(16/27)|m|^3$，在零点处的二次项为零；真实系统在平行背景上已有非零法向微分响应，所以这两个预测在小 $m$ 下相差一个主阶。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

先取 $m>0$，二层的梯度比例为 $t_{\rm hard}/t_{\rm soft}=(a/A)^{1/(p-1)}$。因 $\theta t_{\rm soft}+(1-\theta)t_{\rm hard}=m$，极限分别是 $m/\theta$ 与零，通量趋于 $a(m/\theta)^{p-1}$。因此 $a_\perp\to a\theta^{1-p}$。若 $m<0$，把两层梯度与通量同时反号，有效系数不变。相比之下，平行系数为 $\theta a+(1-\theta)A$，趋于无穷；同一个材料的两个方向可以有完全不同的高对比极限。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

共轭指数为 $p'=3/2$，系数为 $a^*=a^{-1/2}$，即 $1,1/2$。因此共轭层沿切向的能量是
$$
\frac{\langle a^*\rangle}{3/2}|J|^{3/2}
=\frac12|J|^{3/2}.
$$
原材料法向能量是 $(16/9)|m|^3/3$，其标量共轭由 (21.1) 给 $(16/9)^{-1/2}|J|^{3/2}/(3/2)=|J|^{3/2}/2$，一致。取法向通量 $J\mathbf e_1$ 时，$R^{-1}$ 将它送到负切向，而此处能量关于梯度为偶函数，所以符号不改变数值。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

平均是 $(c,d)$，可取零均值势
$$
\psi(x,y)=\frac{\sin(2\pi x)+\cos(2\pi y)}{2\pi}.
$$
其梯度为 $(\cos(2\pi x),-\sin(2\pi y))$，所以 $R\nabla\psi=(-\partial_y\psi,\partial_x\psi)=(\sin(2\pi y),\cos(2\pi x))$。这同时验算了逆旋转在 (21.4) 的方向：将该通量去平均再用 $R^{-1}$，才回到普通梯度。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

周期正确子梯度平均为零，Jensen 给 $\int a_0|\xi+\nabla\varphi|^p/p\ge a_0|\xi|^p/p$，以 $\varphi=0$ 取到。共轭则为 $a_0^{-1/(p-1)}|J|^{p'}/p'$，可由把取上确界的 $\xi$ 选在与 $J$ 同一方向上直接算出。右边只依赖 $|J|$，$R^{-1}$ 保持这一长度，故在均匀标量材料里看不出方向旋转。分层材料的两轴能量不等时，漏掉旋转会选错系数。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

前章给法向通量 $J=(16/9,0)$ 与法向有效系数 $16/9$，所以 $W(1,0)=16/27$。用练习 21.1 的共轭切向能量，
$$
W^*(J)=\tfrac12(16/9)^{3/2}=\tfrac12(4/3)^3=32/27 .
$$
两者和为 $48/27=16/9=J\cdot\xi$。这里不是某一对宏观变量刚好碰巧取等：层内梯度 $4/3,2/3$ 代入各自的三次功率律都得到同一个 $16/9$，所以局部的 Fenchel 等号逐层成立。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

若逐点 $F\le G$，则 $J\cdot \xi-F(\xi)\ge J\cdot\xi-G(\xi)$；在同一组 $\xi$ 上取上确界，所以 $F^*\ge G^*$。因而
$$
\frac{\beta^{-1/(p-1)}}{p'}|J|^{p'}
\ \le\ W^*(J)\ \le\
\frac{\alpha^{-1/(p-1)}}{p'}|J|^{p'} .
$$
大的原能量给任何备选 $\xi$ 较大的成本，导致共轭的最佳净值更小。这一反序是取共轭产生的，不依赖层状几何或二维旋转。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1 解。** 平均导率 $(1+3)/2=2$。差值在前半段为 $-1$，后半段为 $1$，积分给出
$$
 P(r)=\begin{cases}-r,&0\le r\le1/2,\\
 r-1,&1/2\le r\le1.
 \end{cases}
$$
两段在 $1/2$ 相接，端点 $0,1$ 都为零，故可周期延拓，$C=1/2$。$3\varepsilon/4$ 跨越前半周期及后半周期的一半，真实时钟为 $\varepsilon/2+3\varepsilon/4=5\varepsilon/4$。平均时钟为 $2\cdot3\varepsilon/4=3\varepsilon/2$；二者差为 $-\varepsilon/4=\varepsilon P(3/4)$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2 解。** 正弦项在一周期积分为零，平均导率为二，并且
$$
 P(r)=\frac{1-\cos(2\pi r)}{2\pi},
 \qquad C=1/\pi .
$$
原函数非负，在半周期达到最大值。由 (22.2)，$t=\varepsilon/2$ 时真实时钟是 $\varepsilon+\varepsilon/\pi$。余弦只含波数 $\pm1$ 的两模态，它们有相同的乘子，因此
$$
 u_\varepsilon(\varepsilon/2,x)
 =e^{-4\pi^2(\varepsilon+\varepsilon/\pi)}\cos(2\pi x).
$$
平均模型在该时刻则乘 $e^{-4\pi^2\varepsilon}$，不要求两者完全相等。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3 解。** 定理22.2 取 $s=1$ 得
$$
 \sup_{t\ge0}\|(S_\varepsilon(t)-S_0(t))f\|_2
 \le(C\varepsilon)^{1/2}\|\nabla f\|_2 .
$$
取 $s=2$ 得相应上界 $C\varepsilon\|\Delta f\|_2$。这两项分别是初值固定时的 $O(\sqrt\varepsilon)$ 与 $O(\varepsilon)$ 上界；常数依赖初值的相应 Sobolev 半范数。常数初值只有零频，扩散乘子在零频恒为一，故两次演化都保持原初值，误差恰为零。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4 解。** 在 $t_j=\varepsilon_j/4<\varepsilon_j/2$ 内真实导率一直为一，故单频 $j$ 的指数为
$$
 4\pi^2j^2 t_j
 =4\pi^2j^2\frac1{16\pi^2j^2}=1/4.
$$
平均导率二使指数变成 $1/2$。归一化复指数的模态差范数为 $e^{-1/4}-e^{-1/2}$。实余弦 $\sqrt2\cos(2\pi jx)$ 具有范数一，同时包含正、负两个波数；两个波数的平方相同，均乘同一个实衰减因子，所以误差范数仍为上述正数。反例不依赖复值初态。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5 解。** 从时刻 $s$ 出发，波数 $k$ 的乘子是
$$
 \exp\left(-4\pi^2 k^{\mathsf T}
 \left[\int_s^t A(a/\varepsilon)da\right]k\right).
$$
时钟积分等于 $(t-s)\bar A+\varepsilon[P(t/\varepsilon)-P(s/\varepsilon)]$。若 $t-s=\ell\varepsilon$、$\ell$ 是非负整数，则两个 $P$ 的自变量相差整数，原函数的周期性使二者相等，不论起始相位如何。积分恰等于 $(t-s)\bar A$，所以整周期长度的演化与平均热演化一致。这里利用的是所有 Fourier 模态的标量积分时钟，并不要求从零相位开始。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1 解。** 两矩阵对角且交换，平均为 $\bar H=\operatorname{diag}(2,3)$。整周期的精确演化是
$$
 e^{-(\varepsilon/2)H_2}e^{-(\varepsilon/2)H_1}
 =\operatorname{diag}(e^{-2\varepsilon},e^{-3\varepsilon})
 =e^{-\varepsilon\bar H}.
$$
到 $t=3\varepsilon/4$ 则先经历 $\varepsilon/2$ 的 $H_1$、再经历 $\varepsilon/4$ 的 $H_2$。第一坐标的衰减指数是 $\varepsilon/2+3\varepsilon/4=5\varepsilon/4$，第二坐标是 $2\varepsilon+\varepsilon/2=5\varepsilon/2$，所以两个乘子分别为 $e^{-5\varepsilon/4},e^{-5\varepsilon/2}$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2 解。** 令 $E=H_1-H_2$，则前半周期 $H-\bar H=E/2$，后半周期为 $-E/2$，积分得到
$$
 Q(r)=\begin{cases}(r/2)E,&0\le r\le1/2,\\
 ((1-r)/2)E,&1/2\le r\le1.
 \end{cases}
$$
最大系数在 $r=1/2$ 取到，故 $D=\|E\|_{\rm op}/4$。对于例23.4，
$$
 E=\frac12\begin{pmatrix}1&-1\\-1&-1\end{pmatrix},\qquad
 E^2=\frac12I.
$$
它是 Hermitian 矩阵，特征值的模均为 $1/\sqrt2$，故 $D=1/(4\sqrt2)$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3 解。** 交换顺序后，新的单周期矩阵为 $U'=e^{-hH_1}e^{-hH_2}=U^{\mathsf T}$，因为两因子都是实对称矩阵。于是
$$
 U'=\frac12\begin{pmatrix}
 p(1+p)&p(p-1)\\p-1&1+p
 \end{pmatrix},
 \qquad
 U'-U=\frac{(1-p)^2}{2}\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
当 $h>0$ 时 $p<1$，差非零；其大小是单周期的顺序效应。平均矩阵仍为 $(H_1+H_2)/2$，不受这次时间顺序调整影响。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4 解。** 原 $H_1,H_2$ 都是投影，特征值为零、一。各加 $\rho I$ 后谱界为 $\mu=\rho,M=\rho+1$。由于平均矩阵也同样加 $\rho I$，振荡差、原函数与常数 $D$ 均不变，仍为 $1/(4\sqrt2)$。代入 (23.4)，全时间统一误差满足
$$
 \sup_{t\ge0}\|x_\varepsilon(t)-\bar x(t)\|
 \le\frac{\varepsilon}{4\sqrt2}
 \left(1+\frac{2(\rho+1)}{\mathrm e\rho}\right)\|x_0\|.
$$
$\rho>0$ 保证严格耗散；当 $\rho$ 趋零时此上界可能变大，并不等价于实际误差发散。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5 解。** 记一周期精确演化为 $U$、平均演化为 $V$，二者范数均不超过一，且 $\|U-V\|\le K\varepsilon^2$。由于周期从同相位重复，整周期时刻的演化分别为 $U^\ell,V^\ell$。对任意非交换矩阵，恒有望远镜恒等式
$$
 U^\ell-V^\ell
 =\sum_{j=0}^{\ell-1}U^{\ell-1-j}(U-V)V^j
$$
（$\ell=0$ 时误差为零），把每项展开得到相邻两项依次相消。取算子范数，利用压缩性得
$$
 \|U^\ell-V^\ell\|\le\ell K\varepsilon^2\le KT\varepsilon.
$$
证明没有交换任何因子；即使一个周期内存在非交换差，固定有限时间的累计误差仍被快周期尺度控制。

</div>
