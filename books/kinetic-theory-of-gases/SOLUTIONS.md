# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由定义 1.2 的式（1.1），法向速度为 $a$ 和 $3a$ 的分子分别贡献 $\nu a/4$ 和 $3\nu a/4$ 的通量。两种负法向速度都不入射。总通量为 $\nu a$，所以入射分子中法向速度为 $3a$ 的比例为
$$
\frac{3\nu a/4}{\nu a}=\frac34.
$$
两类入射分子的单次法向冲量分别为 $2ma$ 和 $6ma$。将冲量与对应通量相乘后相加，得到
$$
P(\boldsymbol n)=
(2ma)\frac{\nu a}{4}+(6ma)\frac{3\nu a}{4}
=5\rho a^2.
$$
体相中的 $V_n$ 与 $-V_n$ 同分布，且 $\mathbb E[V_n^2]=(a^2+9a^2+a^2+9a^2)/4=5a^2$，有限。因此命题 1.3 的式（1.3）也给出 $P(\boldsymbol n)=5\rho a^2$。体相中两种正法向速度等可能，并不意味着它们在碰撞中等可能。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 设 $\boldsymbol n$ 为任意单位法向。每对相反的速度等可能，故 $V_n$ 与 $-V_n$ 同分布。逐项计算得
$$
\mathbb E[V_n^2]
=\frac{2a^2}{6}\sum_{i=1}^3(\boldsymbol e_i\cdot\boldsymbol n)^2
=\frac{a^2}{3},
$$
最后一步使用 $\boldsymbol n$ 为单位向量。二阶矩有限，所以由命题 1.3 的式（1.3），每个法向的压强都是 $\rho a^2/3$。

取一个将 $\boldsymbol e_1$ 转到 $(\boldsymbol e_1+\boldsymbol e_2)/\sqrt2$ 的旋转 $R$。随机向量 $RV$ 取值 $a(\boldsymbol e_1+\boldsymbol e_2)/\sqrt2$ 的概率为 $1/6$，而 $V$ 取该值的概率为零。因此 $RV$ 与 $V$ 不同分布，不满足定义 1.5。这个例子反驳了“所有方向上的压强相同，就能推出体相速度律各向同性”的逆推。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 例题 1.9 已验证速度律各向同性且有有限二阶矩。由命题 1.6 的投影结论，对任意单位法向，$V_n$ 都与 $V_1$ 同分布，密度为 $f_\sigma$。按式（1.1），法向速度超过 $b\ge 0$ 的入射通量为
$$
\nu\int_b^\infty x f_\sigma(x)\,dx
=\nu\sigma^2 f_\sigma(b),
$$
其中用了 $xf_\sigma(x)=-\sigma^2 f_\sigma'(x)$ 和 $f_\sigma(x)\to 0$。令 $b=0$，得到总入射通量 $\nu\sigma/\sqrt{2\pi}$。把两项通量相除，得到按碰撞取样时法向速度超过 $b$ 的概率
$$
\frac{f_\sigma(b)}{f_\sigma(0)}
=e^{-b^2/(2\sigma^2)}.
$$

入射速度为 $x>0$ 时，壁面所得法向冲量是 $2mx$。用入射通量归一化，一次碰撞的平均法向冲量为
$$
2m\frac{\int_0^\infty x^2 f_\sigma(x)\,dx}
        {\int_0^\infty x f_\sigma(x)\,dx}
=2m\frac{\sigma^2/2}{\sigma/\sqrt{2\pi}}
=m\sigma\sqrt{2\pi}.
$$
分子中的半轴积分由 $f_\sigma$ 的偶性及例题 1.9 的二阶矩计算得到。把平均冲量乘以总通量，得到 $P=m\nu\sigma^2=\rho\sigma^2$，与例题 1.9 一致。

若 $\sigma=0$，总通量和压强仍有定义，且都为零。此时没有碰撞可供取样，因而按碰撞取样的概率和每次碰撞的平均冲量都没有定义。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 例题 1.9 的联合密度 $g(v)$ 只依赖于 $|v|$。对任意 $0\le c<d$，将 $g$ 在 $c<|v|<d$ 的球壳内积分。球坐标的角度积分给出因子 $4\pi$，径向的体积因子为 $s^2\,ds$。因此 $S$ 在 $s>0$ 上的密度为
$$
h(s)=4\pi s^2(2\pi\sigma^2)^{-3/2}e^{-s^2/(2\sigma^2)}
=\sqrt{\frac{2}{\pi}}\frac{s^2}{\sigma^3}e^{-s^2/(2\sigma^2)},
$$
在 $s\le 0$ 可取为零。用 $t=s^2/(2\sigma^2)$ 换元，有 $s^3\,ds=2\sigma^4 t\,dt$，所以
$$
\mathbb E[S]
=\int_0^\infty sh(s)\,ds
=2\sigma\sqrt{\frac{2}{\pi}}\int_0^\infty te^{-t}\,dt
=\sigma\sqrt{\frac{8}{\pi}}.
$$
最后一个积分等于 $1$，可用原函数 $-(t+1)e^{-t}$ 求值。

例题 1.9 给出 $\mathbb E[S^2]=3\sigma^2$。在式（1.5）中用均速的平方代替速率的二阶矩，所得压强与真值之比为
$$
\frac{(\mathbb E[S])^2}{\mathbb E[S^2]}=\frac{8}{3\pi}<1.
$$
这个低估来自取平均与平方的次序：$S$ 不是常量，因而它的方差严格为正。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 概率之和为 $3\sum_{k=1}^\infty4^{-k}=3(1/4)/(1-1/4)=1$。旋转保持球面面积，故 $RU$ 与 $U$ 同分布。给定 $S=2^k a$ 后，由独立性，$V$ 的分布就是 $2^k a\,U$ 的分布，仍然旋转不变。对所有 $k$ 按其概率加权，说明 $V$ 满足定义 1.5。

因为 $|U|=1$，所以 $|V_n|\le S$，而
$$
\mathbb E[S]=3a\sum_{k=1}^\infty 2^{-k}=3a.
$$
由式（1.1），总入射通量不超过 $\nu\mathbb E[S]=3\nu a$，因而有限。

压强要用的是正向法向速度的**二阶**积分。对 $U$ 可以使用命题 1.6 的纯数学结论，因为 $U$ 各向同性且 $\mathbb E[|U|^2]=1$。沿任意单位法向，$U_n=U\cdot\boldsymbol n$ 与 $-U_n$ 同分布，且 $\mathbb E[U_n^2]=1/3$，所以 $\mathbb E[(U_n)_+^2]=1/6$。由独立性并按 $S$ 的取值求和，
$$
\mathbb E[(V_n)_+^2]
=\sum_{k=1}^\infty (3\cdot4^{-k})(2^ka)^2\,\frac16
=\sum_{k=1}^\infty\frac{a^2}{2}
=\infty.
$$
此处能用命题 1.3 的式（1.2），因为法向速度的绝对一阶矩有限。它表明压强积分发散。另一方面，$\mathbb E[|V|^2]=\mathbb E[S^2]=\sum_{k=1}^\infty 3a^2=\infty$，所以不能对 $V$ 使用命题 1.6 的有限二阶矩压强结论。这个速度律虽有有限的碰撞次数通量，却不属于有限压强模型。

</div>

## 第二章

[返回第二章正文](02_maxwell_law_and_entropy.md)

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 球面均匀分布在逐坐标变号下不变，因此 $\mathbb E[V_i]=0$，而 $\mathbb E[V_1V_2]=-\mathbb E[V_1V_2]=0$，两分量不相关。事件 $|V_1|>R/\sqrt2$ 与 $|V_2|>R/\sqrt2$ 各自包含一个正面积的球面帽，故各自有正概率。但二者不能同时发生，否则 $V_1^2+V_2^2>R^2$，与 $|V|=R$ 冲突。交事件的概率为零而两个概率的乘积为正，所以不独立。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 把这两个相互垂直的单位方向补入一组标准正交坐标，取为前两个轴。旋转对称给 $V$ 的联合特征函数 $\Phi(t)=\varphi(|t|)$，其中 $\varphi$ 也是两个坐标共同的边缘特征函数。只用它们相互独立，就有 $\Phi((s,t,0,\ldots,0))=\varphi(s)\varphi(t)$，故 (2.1) 仍成立。后面的正性、连续加法关系和联合特征函数识别，没有用到其他的独立性假设。

若只是坐标置换及单轴变号不变，可取每个坐标独立地以同一概率取 $-1$ 和 $1$。联合规律确实有这些离散对称性，但把头两个坐标的平面转 $45^\circ$ 后，新坐标可能为零，与原来恒取 $\pm1$ 不同。它既不是各向同性，也不是高斯。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 法向投影 $n\cdot V$ 是符号对称的，二阶矩为 $\sum_{i=1}^3 n_i^2s_i^2$，因为不同分量的交叉期望为零。由第一章的 (1.3)，壁面压强 $P(n)=\rho\sum_i n_i^2s_i^2$。三个坐标的二阶矩之和为 $3\bar s^2$，所以按上一节定义，匹配的各向同性分布有每坐标方差 $\bar s^2$。

把联合高斯密度的对数展开，三项平方的均值分别为 $s_i^2$，得到
$$
h(f)=\frac12\log\bigl((2\pi e)^3s_1^2s_2^2s_3^2\bigr),\qquad
h(M)-h(f)=\frac12\log\frac{(\bar s^2)^3}{s_1^2s_2^2s_3^2}.
$$
算术平均不小于几何平均，所以差非负，且只有 $s_1^2=s_2^2=s_3^2$ 时为零。这个等号条件也正是三个方向上的压强一致的条件。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 换元 $w=cv+b$ 的 Jacobian 行列式绝对值为 $|c|^d$，所以
$$
f^\sharp(w)=|c|^{-d}f((w-b)/c),\qquad
u^\sharp=cu+b,\qquad (\sigma^\sharp)^2=c^2\sigma^2.
$$
在熵积分中作同一换元，利用 $\log f^\sharp(cv+b)=\log f(v)-d\log|c|$（零密度处按规定处理），得到 $h(f^\sharp)=h(f)+d\log|c|$。此式在 $h(f)=-\infty$ 时也成立，因为只加了一个有限常数。匹配的 Maxwell 分布也恰由同一仿射变换得到，其熵增加同一个量。因此两个熵的差额不因平移和速度单位的共同缩放而改变；以相对熵表示时也可由换元直接看出。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 两个中心高斯组分分别旋转不变，混合后仍如此。令 $\sigma^2=\alpha a^2+(1-\alpha)b^2$，则每个坐标的二阶矩都是 $\sigma^2$，匹配的 Maxwell 方差为 $\sigma^2I$。在给定选择了哪个组分的条件下两个分量独立，所以
$$
\mathbb E[V_1^2V_2^2]=\alpha a^4+(1-\alpha)b^4,\qquad
\operatorname{Cov}(V_1^2,V_2^2)=\alpha(1-\alpha)(a^2-b^2)^2>0.
$$
匹配的高斯分布其坐标独立，这个协方差应为零；故混合密度与匹配的 Maxwell 密度不同，由定理 2.2 熵严格较低。这里可由两个正高斯组分得到整体上下的指数界，因此两个熵都是有限量。

</div>

## 第三章

[返回第三章正文](03_elastic_collisions_and_boltzmann_h_theorem.md)

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** $(v-w)\cdot n=3/\sqrt2$，所以要从 $v$ 减去 $(3/2,3/2,0)$，并把同一向量加给 $w$，得到
$$
v'=(3/2,-1/2,0),\qquad w'=(1/2,7/2,0).
$$
前后的和均为 $(2,3,0)$。碰前总平方速率为 $10+5=15$，碰后为 $(9+1+1+49)/4=15$。取 $(G,q)$ 坐标后，线性变换在质心坐标上是恒等，在相对速度坐标上只将法向分量取负，切向各分量不变。因此它的行列式为 $-1$；从 $(G,q)$ 换回 $(v,w)$ 只是线性共轭，行列式不变。这也解释了为什么积分换元使用的是其绝对值 $1$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 当 $w=-v$ 时，碰后总能取任意一对 $(r,-r)$，其中 $|r|=|v|$：若 $r\ne v$，选 $n=(v-r)/|v-r|$ 即可。二次函数为偶函数，所以条件要求 $v^{\mathsf T}Av$ 在单位球面常值。取 $v=e_i$ 得所有对角元都等于同一值 $c$；再取 $v=(e_i+e_j)/\sqrt2$ 得 $A_{ij}=0$，因此 $A=cI$。反过来，$c|v|^2$ 通过总能量守恒满足不变量条件。若在三维取 $\phi(v)=v_1^2$，令 $v=e_1,w=-e_1$，用 $n=(e_1-e_2)/\sqrt2$ 碰到 $(e_2,-e_2)$，两粒的 $\phi$ 之和从 $2$ 变成 $0$，故它不是不变量。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 选 $n=e_i$ 时，式 (3.1) 只交换两粒的第 $i$ 个坐标值，不动其他坐标。乘积 $F=f(v)f(w)=\prod_j f_j(v_j)f_j(w_j)$ 不随这个交换改变，所以每个被采样的方向上 $F'=F$，从而 $Q=0$。例如让各 $f_j$ 都是中心高斯但至少有两个方差不同，则 (3.5) 可取指数系数的最大最小值给出两侧界，而这个乘积不是 Maxwell 密度。

定理 3.4 的零耗散分类用的是全单位球面的均匀角测度。它用该测度的全支集将几乎处处成立的 $F'=F$ 升级为每个碰撞方向都成立。离散角选取的支集只有有限个方向，哪怕核在这些方向上都为一，也无法得到其他方向的等式。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 由命题 3.3 及定理 3.4 的时间求导条件，$\boldsymbol u=\int vf_t\,dv$ 和 $\int|v|^2f_t\,dv$ 都固定，故 $\sigma^2=d^{-1}(\int|v|^2 f_t\,dv-|\boldsymbol u|^2)$ 固定。令 $M=M_{\boldsymbol u,\sigma}$。因为
$$
D(f_t\|M)=H(f_t)-\int f_t\log M\,dv
$$
且 $\log M=\text{常数}-|v-\boldsymbol u|^2/(2\sigma^2)$，右侧的第二项仅由质量、均值和二阶矩确定，与时间无关。等价地，它的导数为 $\int Q(f_t,f_t)\log M\,dv=0$，由 (3.4) 中碰撞不变量的括号为零得到。第一项的导数由 (3.6) 为 $-\mathcal D(f_t)$，即所求。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 用球面均匀测度的变号和置换对称性，有 $\mathbb E_n[n_i n_j]=\mathbf1_{\{i=j\}}/d$，并且四阶单项式只要有一个坐标出现奇数次，期望便为零。设 $a=\mathbb E_n[n_1^4]$、$b=\mathbb E_n[n_1^2n_2^2]$。将第一轴旋到 $(e_1+e_2)/\sqrt2$ 再展开四次方，得到 $a=(2a+6b)/4$，即 $a=3b$。对 $(\sum_i n_i^2)^2=1$ 取期望，得 $da+d(d-1)b=1$，故 $b=1/[d(d+2)]$。逐项展开的结果为
$$
\mathbb E_n[(q\cdot n)n]=q/d,\qquad
\mathbb E_n[(q\cdot n)^2nn^{\mathsf T}]
=\frac{|q|^2 I+2qq^{\mathsf T}}{d(d+2)}.
$$
把 $q'=q-2(q\cdot n)n$ 代入 $q'q'^{\mathsf T}$，应用这两式得到
$$
\mathbb E_n[q'q'^{\mathsf T}-qq^{\mathsf T}]
=-\frac4{d+2}\left(qq^{\mathsf T}-\frac{|q|^2}{d}I\right).
$$
现在在 (3.4) 中逐条目以 $(v-u)(v-u)^{\mathsf T}$ 作测试。由于两粒中心后的质心速度不变，两个二阶张量的和在碰前碰后只差 $2(q'q'^{\mathsf T}-qq^{\mathsf T})$。这个因子 $2$ 与弱式中的 $1/2$ 相消。对独立速度对权重 $f_t(v)f_t(w)$，有 $\mathbb E[qq^{\mathsf T}]=\Sigma_t/2$，因为两个中心速度的交叉均值为零。于是
$$
\dot\Sigma_t=-\frac{2\kappa}{d+2}
 \left(\Sigma_t-\frac{\operatorname{tr}\Sigma_t}{d}I\right).
$$
取迹可得 $\operatorname{tr}\Sigma_t=\operatorname{tr}\Sigma_0$，记 $\sigma^2=\operatorname{tr}\Sigma_0/d$，再解这个常系数方程：
$$
\Sigma_t=\sigma^2I+e^{-2\kappa t/(d+2)}(\Sigma_0-\sigma^2I).
$$
这证明方向间的二阶差按显式指数衰减；只跟踪 $\Sigma_t$ 不能据此判定 $f_t$ 已是高斯，或得到整个分布的收敛速度。

</div>
