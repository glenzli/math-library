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

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** $u=(1,2,0)^{\mathsf T}$，故 $|u|^2=5$。中心协方差迹为 $6$，总能量密度 $E=\rho(5+6)/2=11\rho/2$。中心二阶矩为 $\Pi=\rho\operatorname{diag}(4,1,1)$，中心 Gaussian 关于 $c\mapsto-c$ 对称，故 $q=0$。代入式（4.2），动量通量为
$$
\rho u\otimes u+\Pi
=\rho\begin{pmatrix}5&2&0\\2&5&0\\0&0&1\end{pmatrix},
$$
能量通量为
$$
Eu+\Pi u
=\rho\bigl(11/2+4,\ 11+2,\ 0\bigr)^{\mathsf T}
=\rho(19/2,13,0)^{\mathsf T}.
$$
中心二阶矩没有计入共同漂移，而两个通量都需要后者。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 令 $V$ 为随机速度。第一坐标均值是 $2/3-2/3=0$，二阶矩为 $1+(4/3+2/3)=3$。其他两个坐标独立、中心且方差为 $3$，故 $u=0$、$\Pi=3I$。若 $X$ 条件于均值参数 $\mu$ 是 $N(\mu,1)$，则 $\mathbb E[X^3\mid\mu]=\mu^3+3\mu$，所以 $\mathbb E V_1^3=8/3-2/3+3\mathbb E V_1=2$。又由独立性和中心性，$\mathbb E[V_1(V_2^2+V_3^2)]=0$，其他两个分量关于各自的速度符号为奇函数，故
$$
q=\tfrac12\mathbb E[|V|^2 V]=(1,0,0)^{\mathsf T}.
$$
匹配 Maxwell 有相同的 $\rho=1,u=0,\theta=3$，因而也有 $\Pi=3I$，但其 $q=0$。即使知道整个二阶压力张量，也不确定第三阶热流。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 在周期单元上积分式（4.2）。对任何一个坐标，两端的通量相同而外法向相反，故各散度的积分都为零。于是 $\int\rho\,dx$、$\int\rho u\,dx$、$\int E\,dx$ 的时间导数都是零。对一块边界光滑的固定子区域 $D$，动量则满足
$$
\frac d{dt}\int_D\rho u\,dx=-\int_{\partial D}(\rho u\otimes u+\Pi)n\,dS,
$$
其中 $n$ 是外单位法向。右边的净通量可以非零。碰撞守恒排除了域内的碰撞源，却不能排除分子带着动量穿过 $\partial D$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 质量方程给 $D_t\rho=-\rho\nabla_x\cdot u$，压力方程给 $D_t p=-\gamma p\,\nabla_x\cdot u$。两式相除再比较，$D_t(\log p-\gamma\log\rho)=0$，故沿质点运动 $p/\rho^\gamma$ 不变。若以该轨迹进入所给时段的时刻为 $t=0$，散度恒为 $-a$，则沿轨迹有 $\dot\rho=a\rho$、$\dot p=\gamma ap$，从而 $\rho(t)=\rho(0)e^{at}$、$p(t)=p(0)e^{\gamma at}$。这只给定一条轨迹上的变化，不证明存在满足附加要求的全空间压缩流场。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 由波动方程、初始压力与 $\pi_t(x,0)=-\gamma p_*\partial_x w(x,0)=0$，取
$$
\pi(x,t)=P\cos(kx)\cos(c_skt),\qquad
w(x,t)=\frac{P}{\rho_*c_s}\sin(kx)\sin(c_skt).
$$
第二式也可由 $\rho_*w_t=-\partial_x\pi$ 直接积分得到。它给出 $-\gamma p_*\partial_x w=-Pk c_s\cos(kx)\sin(c_skt)=\pi_t$，因为 $\gamma p_*=\rho_*c_s^2$。质量方程与压力方程相减可见 $r-\pi/c_s^2$ 不随时间改变；所给初值使它为零，所以 $r=\pi/c_s^2$，且 $r_t=-\rho_*\partial_x w$。如只把 $r(x,0)$ 改为另一函数，则 $\pi,w$ 不变，而 $r$ 在上述波动解上加上不随时间变化的初始差。三式与相应初值都满足。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 质量为 $1$、均值零，中心协方差的迹为 $6$，故匹配 Maxwell 是中心方差 $2I$ 的 Gaussian。由齐次式（5.3）中两项都有零均值，协方差就是两者的线性组合：
$$
\Sigma(t)=2I+e^{-\nu t}\operatorname{diag}(2,-1,-1).
$$
迹恒为 $6$，故总能量恒为 $3$。尽管初态并非各向同性，初态与目标都关于 $v\mapsto-v$ 对称，凸组合仍保持这一性质，所以奇次中心热流始终为零。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 对三维中心 Gaussian，若坐标方差为 $\theta$，则 $\mathbb E|V|^2=3\theta$、$\mathbb E|V|^4=3(3\theta^2)+6\theta^2=15\theta^2$，因为平方平方展开包含三个单坐标四阶矩和三个两坐标交叉项的两倍。初始二阶矩为 $(3+9)/2=6$，初始四阶矩为 $(15+135)/2=75$。匹配 Maxwell 的方差为 $2$，故二阶矩同为 $6$、四阶矩是 $60$。式（5.3）遂给
$$
\int |v|^2 f_t\,dv=6,\qquad
\int |v|^4 f_t\,dv=60+15e^{-\nu t}.
$$
前者由碰撞守恒限制住了，后者只受到所选的松弛动力学约束，仍向目标变化。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 写标准 Gaussian 均值为 $\mathbb E_*$，令 $R(v)=|v|^2$。对 $\nabla_v\cdot(v R^j M_*)$ 积分，边界项由 Gaussian 衰减消失，得到
$$
\mathbb E_* R^{j+1}=(d+2j)\mathbb E_*R^j\qquad(j\ge0).
$$
因此 $\mathbb E_*R=d$、$\mathbb E_*R^2=d(d+2)$、$\mathbb E_*R^3=d(d+2)(d+4)$。三道待投影函数的各线性系数都因奇偶性取零。对 $v_1^2$，常数系数为 $1$，由坐标对称性 $\mathbb E_*[v_1^2 R]=\mathbb E_*R^2/d=d+2$，故 $\langle v_1^2,C\rangle_*=2$，从而 $P(v_1^2)=1+C/d=R/d$。对 $v_1^2-v_2^2$，交换两坐标使常数与 $C$ 系数都变号，故投影为零。最后 $R^2$ 的常数系数为 $d(d+2)$，$C$ 内积为 $\mathbb E_* R^3-d\mathbb E_*R^2=4d(d+2)$，所以
$$
P(|v|^4)=d(d+2)+2(d+2)(|v|^2-d).
$$

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** $Pg=0$ 意味着所有三个矩的初始改变都为零，故精确齐次解是 $f_t=M_*(1+\varepsilon e^{-\nu t}g)$。对 $|s|\le1/2$，有 $(1+s)\log(1+s)-s=s^2/2+O(|s|^3)$，余项常数可由这个区间上的三阶导数界保证。代入 $s=\varepsilon e^{-\nu t}g(v)$ 并乘 $M_*$ 积分，得
$$
D(f_t\|M_*)=\frac{\varepsilon^2}{2}e^{-2\nu t}\|g\|_*^2
 +O\!\left(|\varepsilon|^3e^{-3\nu t}\int |g|^3 M_*\,dv\right).
$$
一般估计只要求相对熵有限，不要求密度比逐点接近 $1$；此处的二倍速率是小扰动下二次主项的速率，不是整个非线性相对熵对任意初值恒等的速率。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 初值的速度依赖是 $v_2$，在守恒投影空间内，故 $(I-P)g_0=0$。由线性方程，
$$
\partial_tg(0)=-v\cdot\nabla_xg_0=k\sin(kx_1)v_1v_2.
$$
$v_1v_2$ 与 $1$、每个线性坐标、$C$ 都正交，可以对两个 Gaussian 坐标取奇偶性；它的加权平方范数为 $\mathbb E_*[v_1^2v_2^2]=1$。因此 $(I-P)\partial_tg(0)$ 就是上述非零项。由范数可微和投影有界，$(I-P)g(t)=t(I-P)\partial_tg(0)+o(t)$ 于时空使用的 $L^2(dx\,M_*dv)$（对空间归一化积分）。取范数平方，并用 $\int\sin^2(kx_1)\,dx=1/2$，得到
$$
\int\|(I-P)g(x,\cdot,t)\|_*^2\,dx=\frac{k^2}{2}t^2+o(t^2).
$$
这说明初始熵型范数没有碰撞耗散，也不能保证之后仍一直没有。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 齐次时空间导数都为零。相加得 $f_++f_-=a+b$，作差得 $\partial_t(f_+-f_-)=-\nu(f_+-f_-)$，初值差为 $a-b$。因此
$$
f_\pm(t)=\frac{a+b}{2}\pm\frac{a-b}{2}e^{-\nu t},\qquad
j(t)=v(a-b)e^{-\nu t}.
$$
左右两群分别以 $\nu/2$ 的速率向另一群转移，作差后两个方向对差的影响同号，所以差和通量的衰减率是 $\nu$，是单粒子换向率的两倍。两群始终非负，因为两式都可写成 $a,b$ 的凸组合。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 令 $\gamma=\nu/2$，写 $\rho(t,x)=\rho_*+\eta d(t)\cos(kx)$。通量平均由初值为零一直为零，用第一条 (6.3) 得 $j=-(\eta/k)d'\sin(kx)$。密度系数满足 $d''+2\gamma d'+v^2 k^2d=0$，初值 $d(0)=1,d'(0)=0$。当 $vk>\gamma$，设 $\Omega=\sqrt{v^2k^2-\gamma^2}$，则
$$
d(t)=e^{-\gamma t}\bigl[\cos(\Omega t)+(\gamma/\Omega)\sin(\Omega t)\bigr],\qquad
j(t,x)=\eta v^2k\,e^{-\gamma t}\frac{\sin(\Omega t)}{\Omega}\sin(kx).
$$
当 $vk=\gamma$，重根解给 $d(t)=e^{-\gamma t}(1+\gamma t)$，对应 $j(t,x)=(\eta\gamma^2/k)t e^{-\gamma t}\sin(kx)$。两式的初值均正确。分别求 $d'$ 和 $d''$ 即可核对第一条 (6.3)；第二条化为同一个 $d$ 的二阶方程，所以也满足。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 初始 $f_{\pm,0}=(\rho_*\pm (j_*/v)\sin(kx))/2$，给定振幅保证非负。写 $\rho=\rho_*+d(t)\cos(kx)$，由 $\partial_t\rho=-\partial_xj$ 得 $d(0)=0,d'(0)=-k j_*$。两根 $\lambda_\pm=-\nu/2\pm\sqrt{\nu^2/4-v^2k^2}$ 不同，因此
$$
d(t)=-k j_*\,\frac{e^{\lambda_+t}-e^{\lambda_-t}}{\lambda_+-\lambda_-}.
$$
它确有要求的初值，并满足该模态的二阶方程。配上 $j=-d'(t)\sin(kx)/k$ 即恢复初始通量并满足两条 (6.3)。在 $t=0$ 的导数已经非零，所以一开始均匀的密度立即产生非均匀成分；初始的通量分布本身提供了这个变化。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 乘第一条 (6.3) 以 $v^2\rho$、乘第二条以 $j$ 后相加并积分，
$$
\frac{d}{dt}\left(\tfrac12\int(v^2\rho^2+j^2)\,dx\right)
=-v^2\int\partial_x(\rho j)\,dx-\nu\int j^2\,dx=-\nu\int j^2\,dx .
$$
若初值 $j=0$ 而 $\rho$ 不常，例如 $\rho=1+\tfrac12\cos(2\pi x/L)$，在初始瞬间能量导数为零，但 $\partial_t j=-v^2\partial_x\rho$ 不恒为零，故非稳态。若在一段正长度时间区间中能量恒定，连续性及上式给整个区间里 $j=0$。再用动量式得 $\partial_x\rho=0$，用连续性方程得 $\partial_t\rho=0$，于是确为均匀平衡。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 取差 $g_\pm$，其初值在 $[a,b]$ 为零。令 $T_*=(b-a)/(2v)$。在指定锥内的 $(t,x)$，(6.2) 的根据坐标 $x\mp vt$ 属于 $[a,b]$。对每个 $0\le s\le t$，有
$$
x\mp v(t-s)\ge a+vt-v(t-s)=a+vs,\qquad
x\mp v(t-s)\le b-vt+v(t-s)=b-vs.
$$
因此积分所访问的点都还在同一锥内。设 $M$ 是该闭锥上两个差场绝对值的最大值，连续性和紧性保证有限。用 (6.2) 估计，锥中任何点的绝对值都不大于 $(1-e^{-\nu t/2})M\le(1-e^{-\nu T_*/2})M$，取最大值后只能 $M=0$。若 $a=b$，锥退化为初始一点，结论由初值直接得到。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 链式法则给 $\partial_t f^\varepsilon=\varepsilon^{-2}\partial_s f$、$\partial_x f^\varepsilon=\varepsilon^{-1}\partial_X f$，故将原式整体乘 $\varepsilon^{-2}$，输运系数成为 $\pm v/\varepsilon$、松弛系数成为 $\nu/(2\varepsilon^2)$，即 (7.1)。相加得到 $\rho_t^\varepsilon+J_x^\varepsilon=0$。作差乘 $v/\varepsilon$ 得 $J_t^\varepsilon+(v^2/\varepsilon^2)\rho_x^\varepsilon=-(\nu/\varepsilon^2)J^\varepsilon$。跟第六章一样求 $\rho^\varepsilon$ 的第二次时间导数并代回，
$$
\varepsilon^2\rho^\varepsilon_{tt}+\nu\rho^\varepsilon_t=v^2\rho^\varepsilon_{xx}.
$$
原周期 $L_0$ 在 $X$ 中，所以当 $x$ 增加 $\varepsilon L_0$，$x/\varepsilon$ 恰好增加 $L_0$。因而新解以 $\varepsilon L_0$ 为周期；若想由此得到固定的宏观周期 $L$，可从微观周期 $L/\varepsilon$ 出发。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 由密度与通量的线性关系，该选择唯一：
$$
f_{\pm,0}^\varepsilon=\frac12\left(\rho_0\mp\frac{\varepsilon D}{v}\rho_0'\right).
$$
逐点相加给 $\rho_0$，相减乘 $v/\varepsilon$ 给 $-D\rho_0'$。若 $M=\|\rho'_0\|_\infty>0$，充分条件是 $0<\varepsilon\le mv/(DM)$，因为此时待减项的绝对值不超过 $m$。若 $M=0$，左右初始密度都是 $\rho_0/2$，对任意 $\varepsilon$ 都非负且已匹配零通量。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 令 $z=4\varepsilon^2v^2k^2/\nu^2\in(0,1)$。将慢根分母提出 $\nu$，得到
$$
-\lambda_{\mathrm{slow}}-Dk^2
=Dk^2\left(\frac{2}{1+\sqrt{1-z}}-1\right)
=Dk^2\frac{z}{(1+\sqrt{1-z})^2}.
$$
右端在 $0$ 与 $Dk^2z=4\varepsilon^2v^4k^4/\nu^3$ 之间。这个估计仅给固定 $k$ 的 $O(\varepsilon^2)$，因常数含 $k^4$，而且根为实的前提也随 $k$ 变化。它不能直接用作全频一致的时间误差估计。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 热解为 $\rho(t,x)=\rho_*+Ae^{-Dk^2t}\cos(kx)$，从而 $J^0=DkAe^{-Dk^2t}\sin(kx)$，$\partial_tJ^0=-D^2k^3Ae^{-Dk^2t}\sin(kx)$。由 $\int_0^L\sin^2(kx)\,dx=L/2$ 并积分时间指数，
$$
\int_0^T\|\partial_tJ^0(t)\|_2^2\,dt
=\frac{L A^2 D^3 k^4}{4}\left(1-e^{-2Dk^2T}\right).
$$
初值完全匹配，$\mathcal E(0)=0$；定理 7.1 的证明给 $\tfrac12v^2\|\rho^\varepsilon(T)-\rho(T)\|_2^2\le \varepsilon^4/(2\nu)$ 乘刚算出的积分。因此上界为
$$
\|\rho^\varepsilon(T)-\rho(T)\|_2
\le \frac{\varepsilon^2 |A|D^{3/2}k^2\sqrt L}{2v\sqrt\nu}
\sqrt{1-e^{-2Dk^2T}}.
$$
这一表达式在 $T=0$ 时为零，且对大时间有统一上界。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 初值空间齐次，解保持齐次，$\rho^\varepsilon=\rho=\rho_*$、$J^0=0$。$J^\varepsilon$ 由第二条 (7.2) 纯指数衰减，
$$
J^\varepsilon(t)=\frac{v\alpha}{\varepsilon}e^{-\nu t/\varepsilon^2},\qquad
\int_0^T\|J^\varepsilon(t)\|_2^2\,dt
=\frac{Lv^2\alpha^2}{2\nu}\left(1-e^{-2\nu T/\varepsilon^2}\right).
$$
在固定 $T>0$ 时，积分趋于非零常数 $Lv^2\alpha^2/(2\nu)$。但是任意固定 $t_0>0$ 后，$|J^\varepsilon(t)|$ 的上界 $(v|\alpha|/\varepsilon)e^{-\nu t_0/\varepsilon^2}$ 趋于零。因此通量没有在包含零时刻的 $L^2$ 区间上强收敛，却在每个避开初始时刻的时间区间上一致收敛到零。这和密度本来就等于热解并不矛盾。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 由 $\pi_1 a=\pi_2 b$ 与 $\pi_1+\pi_2=1$ 得 $\pi=(b,a)/(a+b)$，故速度均值是 $(ba-ab)/(a+b)=0$。矩阵 $Q$ 的非零特征值为 $-(a+b)$；这里的速度向量本身就在那个特征方向上。其方差为 $(b a^2+a b^2)/(a+b)=ab$，所以
$$
D=\langle v,(-Q)^{-1}v\rangle_\pi=\frac{ab}{a+b}.
$$
$v$ 的方差和衰减速率同时参与了这个系数。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 平均速度为零，$(-Q)^{-1}$ 在零均值向量上乘 $1/\lambda$。因此
$$
D=\frac1{2\lambda}\left[
\binom10(1,0)+\binom11(1,1)\right]
=\frac1\lambda\begin{pmatrix}1&1/2\\1/2&1/2\end{pmatrix}.
$$
两坐标的长时方差除以 $2t$ 后分别趋于 $1/\lambda$、$1/(2\lambda)$，而互协方差除以 $2t$ 后趋于 $1/(2\lambda)$，非零。矩阵在给定坐标下并非对角，不能把“每个速度的正负成对”当成“坐标之间不相关”。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 两组速度均值为零，加权平方范数均为 $2/3$。直接乘矩阵得 $Qv=-v$、$Q\widetilde v=-3\widetilde v$。因此两个相关函数分别是 $(2/3)e^{-t}$ 与 $(2/3)e^{-3t}$，积分得 $D=2/3$ 与 $\widetilde D=2/9$。虽然在一个时刻看到的方差完全相同，第二组更快落入不相关的状态，长时位移的扩散就较慢。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 平稳相关为 $\sigma^2e^{-\lambda s}$。由 (8.3)，
$$
\operatorname{Var}X_t
=2\sigma^2\int_0^t(t-s)e^{-\lambda s}\,ds
=2\sigma^2\left(\frac{t}{\lambda}-\frac{1-e^{-\lambda t}}{\lambda^2}\right).
$$
短时展开 $1-e^{-\lambda t}=\lambda t-\lambda^2t^2/2+O(t^3)$，得到 $\sigma^2t^2+O(t^3)$，即先近似按初速度运动。长时为 $2(\sigma^2/\lambda)t+O(1)$，其线性系数是 $2D$，符合协方差极限。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 线性变换后的速度仍是零均值。由 (8.2) 的胞问题是线性的，每个新速度分量的解就是按 $A$ 的该行将旧解线性组合。因此新张量为 $A D A^{\mathsf T}$；也可从位移本身变成 $A X_t$ 后立即看出协方差的同样变换。新空间的方向 $u$ 的扩散量是 $(A^{\mathsf T}u)^{\mathsf T}D(A^{\mathsf T}u)$。投影到一根轴时，只读出老张量在对应方向的二次型；若原速度在那根轴上恒无分量，投影仍没有扩散。一般矩阵变换的张量秩也不会超过原秩。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** $V_k\mathbf1=(ck,-ck)$，故 $w_k=(ck,-ck)/\lambda$。两个状态中 $V_kw_k$ 都为 $c^2k^2/\lambda$，因而 $D_k=c^2k^2/\lambda$、$c_k=0$。把这些代入慢模残差式得 $i\varepsilon r(t)D_k w_k$，其固定频率范数为 $O(\varepsilon)|r_0|$。扩散方程的系数正是 $c^2/\lambda$，与第八章“速度方差除以速率”一致。这里的 $\lambda$ 是零均值模衰减率，若把单向翻转率写成 $\eta$，这个 $\lambda$ 就是 $2\eta$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 零频的 $V_0=0$，$D_0=0$，故没有输运或扩散衰减。真解精确为
$$
z^\varepsilon_0(t)=r_0\mathbf1+e^{tQ/\varepsilon^2}g_0 .
$$
密度模恒为 $r_0$；初层始终零均值，范数至多是 $e^{-\gamma t/\varepsilon^2}\|g_0\|_\pi$。所以全空间总质量守恒并不要求初始各个速度的质量比例已经平衡。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 设初值的频率集合为有限集 $K$；方程不混合不同空间频率，所以其他模始终为零。用 (9.5) 分别控制每个模，再由 Parseval 等式平方相加，得到
$$
\sup_{0\le t\le T}\|f^\varepsilon-\rho\mathbf1-e^{tQ/\varepsilon^2}(I-P)f_0\|_2
\le \varepsilon\left(\max_{k\in K}C_{k,T}\right)\|f_0\|_2 .
$$
常数可对有限集取最大；一般 $L^2$ 初值的频率不有界，不能假定 $C_{k,T}$ 对全格点有同样的上界。定理证明用的是先截断、再让尾部变小，所以给出收敛，但没有由此给所有初值统一的线性速率。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 第二方向的速度向量恒为零，故对应胞问题的解为零，由 (8.2) 得 $D_{21}=D_{12}=D_{22}=0$。初始只依赖 $x_2$ 时，仅有 $k=(0,k_2)$ 模，此时 $V_k=0$。因此各点的真演化只是 $e^{tQ/\varepsilon^2}f_0(x_2)$，其速度平均始终是原来的 $\rho_0(x_2)$；不会产生别的空间频率。式 (9.6) 的右边对这类函数也恒为零，正好给出同一个不变密度。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 链式法则给 $\partial_t g^\varepsilon=(\partial_t f^\varepsilon)+\varepsilon^{-1}\bar v\cdot\nabla f^\varepsilon$，各项都在移动后的坐标取值，而速度碰撞 $Q$ 与平移交换。因此新方程的输运速度是 $v_i-\bar v$，均值为零。旧坐标中，第 $k$ 个密度模是移动坐标里的该模乘上 $e^{-ik\cdot\bar v\,t/\varepsilon}$。若 $k\cdot\bar v\ne0$，且该模极限在某固定 $t>0$ 非零，就可沿两列趋零的 $\varepsilon$ 分别使相位为 $1$ 与 $-1$，旧坐标的模态没有极限。先扣除快速平移是这类问题中真实的模型选择，不是记号上的装饰。

</div>


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 此时 $g=0,\ J=0$，所以 $\operatorname{Re}\langle z,Qz\rangle_\pi=0$，普通能量导数为零。但（10.1）给 $J'=-ir\alpha m$，因此 $\operatorname{Re}(i\overline mJ)$ 的导数为 $r\alpha|m|^2$。故修正能量导数是 $-\eta\chi(r)\alpha|m|^2<0$。修正项记录到此时虽无微观偏差，输运却正在产生它。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 取 $f_i(x)=1+\tfrac12\cos(k_*\cdot x)$ 对所有 $i$ 相同。它非负且非恒定，碰撞项因 $Q\mathbf1=0$ 恒为零；输运项是 $-\tfrac12(v_i\cdot k_*)\sin(k_*\cdot x)$，也为零。谱隙只耗散与 $\mathbf1$ 正交的速度分量，而这个状态对每个位置都恰在常数速度子空间内，故谱隙不能排除它。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 波数为 $2\pi k/L$，$k\in\mathbb Z^d$，最小非零长度是 $r_{\min}=2\pi/L$。$\chi(r)$ 随 $r$ 增加，所以非零模式的统一指数速率可取 $(2/3)c_0(2\pi/L)^2/[1+(2\pi/L)^2]$，前因子 $\sqrt3$ 不变。零波数上的微观部分至少以 $\gamma$ 衰减，不会降低这个速率，因 $c_0\le\gamma/2$。固定速度与碰撞数据，这个保证的速率在 $L\to\infty$ 时与 $L^{-2}$ 同阶；它不是对各个模型实际最慢衰减率的精确刻画。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 输运矩阵是反自伴的，故 $(\|z\|_\pi^2)'=2\operatorname{Re}\langle z,Qz\rangle_\pi\ge-2\|Q\|_{\pi\to\pi}\|z\|_\pi^2$，积分并开平方得到下界。固定 $t>0$，取一个频率为 $k$ 的初值，归一化为 $L^2$ 范数一。演化不产生别的频率，故时刻 $t$ 的 $H^s$ 范数至少为 $(1+|k|^2)^{s/2} e^{-\|Q\|_{\pi\to\pi}t}$。让 $|k|\to\infty$ 就否定了有界性。这不妨碍所有非零模式随时间统一衰减，只是否定额外的空间平滑。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 平均速度为零，协方差 $\Sigma=\operatorname{diag}(v^2/2,w^2/2)$，故最大可用下界 $a_*=\min(v^2,w^2)/2$，在较小速度的坐标方向取到。因为 $P$ 为正交投影，$Q$ 在零均值部分为 $-\gamma I$，范数为 $\gamma$。第八章定义的泊松方程 $-Q u=v_{\mathrm{coord}}$ 在该子空间上给 $u=v_{\mathrm{coord}}/\gamma$，所以扩散张量为 $\Sigma/\gamma$。减小任一坐标方向的速度会使该方向的方差与扩散系数同时变小，统一下界由较弱者决定。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** $D=1,\ell_\varepsilon=\varepsilon$，故斜率是 $-2/(1+2\varepsilon)$，通量 $j_\varepsilon=2/(1+2\varepsilon)$。两群密度为 $f_+(x)=1-x/(1+2\varepsilon)$、$f_-(x)=(1-x)/(1+2\varepsilon)$；在 $[0,1]$ 都非负，且 $f_+(0)=1,f_-(1)=0$。均匀差是 $\|\rho_\varepsilon-\rho_D\|_\infty=2\varepsilon/(1+2\varepsilon)$，由（11.5）或直接相减得到。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 从（11.4），$\rho_\varepsilon(-\ell_\varepsilon)=2a$，由 $m_\varepsilon(L+2\ell_\varepsilon)=2(b-a)$ 得 $\rho_\varepsilon(L+\ell_\varepsilon)=2b$。通量为
$$
j_\varepsilon=\frac{2(a-b)}{L/D+2\ell_\varepsilon/D}
              =\frac{2(a-b)}{L/D+2\varepsilon/v}.
$$
于是体内阻力是 $L/D$，两端分别增加 $\ell_\varepsilon/D=\varepsilon/v$。当 $a=b$ 通量为零，公式仍成立，不需把零通量当除数。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 左端由（11.3）得 $j=(v/\varepsilon)(2a-\rho)$，将其及时间导数代入（11.2），得 $(\varepsilon^2\partial_t+\nu)(\rho(t,0)-2a(t))=\varepsilon v\,\rho_x(t,0)$。右端 $j=(v/\varepsilon)(\rho-2b)$，所以 $(\varepsilon^2\partial_t+\nu)(\rho(t,L)-2b(t))=-\varepsilon v\,\rho_x(t,L)$。若数据与解均静态，左端是 $\rho(0)-\ell_\varepsilon\rho_x(0)=2a$，右端是 $\rho(L)+\ell_\varepsilon\rho_x(L)=2b$，和命题符号一致。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 写 $k=\pi/L$。端点导数是 $B k e^{-D k^2t}$ 和 $-B k e^{-D k^2t}$，平方相加为 $2B^2 k^2 e^{-2D k^2t}$。所以边界积分为 $(B^2/D)(1-e^{-2D k^2t})$，在 $t>0,B\ne0$ 时严格为正，且永不超过 $B^2/D$。它看的是端点的梯度，不是两个给定端点值之间的差。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 周期边界上输运分部积分没有边界通量。定理的其余代数不变，故 $E_{\rm err}(t)\le E_{\rm err}(0)+\ell_\varepsilon^2\varepsilon^2\int_0^t\|u_{tx}\|_2^2ds/(4\nu)=O(\varepsilon^4)$。与修正态 $f_{\pm,\mathrm{app}}$ 比较的全状态 $L^2$ 误差因而为 $O(\varepsilon^2)$，总密度误差同样。若改与未修正的 $u/2$ 各分量比较，$\ell_\varepsilon u_x/2$ 自身一般是 $O(\varepsilon)$，不能说该全状态也达到二阶。开端点估计统一留下了 $O(\varepsilon)$ 的边界能量注入，故其平方根口径的保证较弱。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 对充分小的 $\varepsilon$ 反射比例合法，且
$$
\kappa_\varepsilon=\frac{vc\,\varepsilon^{\alpha-1}}{2-c\varepsilon^\alpha}
\sim \frac{vc}{2}\varepsilon^{\alpha-1}.
$$
所以 $\alpha<1$ 时趋于无穷，通量有界时强制端点密度贴到储库；$\alpha=1$ 给有限非零 Robin 交换；$\alpha>1$ 时系数趋零，端点密度差有界时通量趋零。这些从系数到读数的推断都按所列条件使用，不是单凭尺度就已证明抛物极限。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 需 $0<\varepsilon\le1/2$，取 $r_0=(1-2\varepsilon)/(1+2\varepsilon)$、$r_L=(1-\varepsilon)/(1+\varepsilon)$。因 $D=1$，稳态 $j=3/(1+1/2+1)=6/5$，$\rho(x)=12/5-6x/5$。左侧 $2(\rho(0)-3)=-6/5$，正好等于 $-j$；右侧 $\rho(1)-0=6/5$，等于 $j$。左侧补入、右侧流出，符号相反但符合同一个向外通量约定。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 左端全反射强制 $j(0)=0$；稳态时处处通量相同，所以 $j=0$、密度常值。右端交换系数正，零通量要求这个常值为 $g_L$。若两端全反射，积分 $\rho_t=-j_x$ 给总质量 $\int_0^L\rho dx$ 恒定，因此与给定初态质量相容的常值稳态只能是其空间平均。没有在此证明从任意初态都会趋于这个稳态。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 相减得 $n_b z=\kappa_{\varepsilon,b}w+(\kappa_{\varepsilon,b}-\kappa_b)(u-g_b)$。在能量式中，主要的边界耗散为 $\kappa_{\varepsilon,b}|w|^2$；其余边界积分绝对值至多
$$
\frac12\int_0^T\!\kappa_{\varepsilon,b}|w|^2ds+
\frac12\int_0^T\!
\frac{|\kappa_{\varepsilon,b}-\kappa_b|^2}{\kappa_{\varepsilon,b}}|u-g_b|^2ds.
$$
小 $\varepsilon$ 时分母有正下界，前项吸收进耗散，后项为 $O(\varepsilon^2)$。于是即使内源和初值都准备到 $O(\varepsilon^4)$，这条能量界也只能直接给 $O(\varepsilon)$ 的密度误差。若参考系数为零，则不能照搬用于分母的正下界。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 由于 $w(0)=0$ 而 $\|z(0)\|_2=O(1)$，$E(0)=O(\varepsilon^2)$。能量式因此给 $\sup_{t\le T}\|w(t)\|_2=O(\varepsilon)$；这个上界本身不是最优性断言。若要让同一能量方法给 $O(\varepsilon^2)$，可准备 $\|w(0)\|_2=O(\varepsilon^2)$ 与 $\|z(0)\|_2=O(\varepsilon)$，它们恰使两项能量都为 $O(\varepsilon^4)$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 由例 13.3，$M'(x)=(L-2x)/(2D)$。因此 $H_+(x)-H_-(x)=2\ell_\varepsilon M'(x)=(\varepsilon/v)(L-2x)$。起始方向等概率时只剩 $M(x)$；再对均匀位置平均，$\tfrac1L\int_0^L x(L-x)/(2D)\,dx=L^2/(12D)$，故期望为 $L^2/(12D)+L/(2\kappa)$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 对时间问题，$D M''=-1$ 与左侧零导数推出 $D M'=-x$。右端 $D M'(L)+\kappa_L M(L)=0$ 给 $M(L)=L/\kappa_L$，所以
$$
M(x)=L/\kappa_L+(L^2-x^2)/(2D).
$$
对吸收地点问题，左侧零导数与 $M''=0$ 使 $M$ 常值；右侧边界要求 $M-1=0$，故它恒为一，方向修正也为零。左端没有吸收概率，且命题 13.1 已保证最后必被吸收。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 写 $\xi=D/\kappa$，方向平均概率为 $M(x)=(x+\xi)/(L+2\xi)$。在中点 $M=1/2$，斜率为 $1/(L+2\xi)$，故两个答案为
$$
H_+(L/2)=\frac12+\frac{\ell_\varepsilon}{L+2\xi},\qquad
H_-(L/2)=\frac12-\frac{\ell_\varepsilon}{L+2\xi}.
$$
空间反射把左右互换并翻转初始速度，所以两概率互补；它不会要求有给定朝向的单条概率都等于 $1/2$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** $\kappa_b=v/\varepsilon$，所以 $D/\kappa_b=\ell_\varepsilon=O(\varepsilon)$。吸收时间的平均式为 $x(L-x)/(2D)+L\varepsilon/(2v)$，概率的平均式为 $(x+\ell_\varepsilon)/(L+2\ell_\varepsilon)$。两者的空间导数在固定区间一致有界，方向修正 $\pm\ell_\varepsilon M'$ 为 $O(\varepsilon)$。令 $\varepsilon\downarrow0$，即得所列两个极限。这是由精确后向边界值公式推得，不需要先假设某种路径极限。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** $D=1,\ell_\varepsilon=\varepsilon$。对时间问题，写 $M=-x^2/2+c x+d$。左条件给 $c=2d$，右条件给 $-1+c+(-1/2+c+d)=0$，解得 $c=3/5,d=3/10$。故 $M(1/4)=67/160$、$M'(1/4)=7/20$，两个时间为 $67/160\pm7\varepsilon/20$。对右端概率，方向平均是 $(x+1/2)/(1+1/2+1)$，所以在 $x=1/4$ 分别为 $3/10\pm 2\varepsilon/5$。两个正号都对应正速度；它在本位置比负速度更容易去右侧，但不保证更快吸收，因为右墙比左墙反射更强。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 一个换向时刻在 $[0,t]$ 均匀；不论从哪个方向出发，正速时长占比都均匀在 $[0,1]$。位移因此均匀在 $[-vt,vt]$，条件密度是 $1/(2vt)$，而该事件概率为 $e^{-\lambda t}\lambda t$，故无条件贡献为 $e^{-\lambda t}\lambda/(2v)$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 正速起始的三段方向为正、负、正，所以 $Y$ 密度是 $2y$，其均值为 $2/3$，$X_t$ 均值为 $vt/3$。若负速起始则密度变为 $2(1-y)$，两者等权后恰均匀，位移均值为零。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 若 $s\le r$，$\epsilon_s\epsilon_r=(-1)^{N_r-N_s}$，由 Poisson 生成函数其期望为 $e^{-2\lambda(r-s)}$。等权初态下速度均值为零，所以
$$
\operatorname{Var}X_t=2v^2\int_0^t(t-u)e^{-2\lambda u}\,du
=v^2\left(\frac{t}{\lambda}-\frac{1-e^{-2\lambda t}}{2\lambda^2}\right).
$$
短时间展开为 $v^2 t^2+O(t^3)$；长时间为 $v^2t/\lambda+O(1)$，即扩散常数 $v^2/(2\lambda)$ 的线性方差。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 级数给 $I_0(w)\to1$ 和 $I_1(w)/w\to1/2$。以 $w=\lambda\sqrt{t^2-(x/v)^2}$ 代入，得内部密度趋于 $\lambda e^{-\lambda t}(1+\lambda t/2)/(2v)$。一个有限密度值对单点积分为零；端点的非零原子仍需单独列出。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 末速与初速相同等价于 $N_t$ 为偶数。由偶次 Poisson 级数，其概率为 $e^{-\lambda t}\cosh(\lambda t)$。所以条件在偶次数上，零次概率为 $1/\cosh(\lambda t)$。除概率为零的重合时刻外，有换向即两种速向都持续正时间，故 $\{|X_t|=vt\}$ 等价于没有换向；边缘位置的相应条件概率正是这个值。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 在 $\theta=0$，$D=\lambda$，故括号等于 $e^{\lambda t}$。近零时 $D=\lambda+(v^2/2\lambda)\theta^2+O(\theta^4)$，且 $\lambda/D=1-(v^2/2\lambda^2)\theta^2+O(\theta^4)$。代回得到二阶系数
$$
\frac{v^2t}{2\lambda}-\frac{v^2}{2\lambda^2}e^{-\lambda t}\sinh(\lambda t).
$$
乘以二并用对称性给的均值零，方差为 $v^2(t/\lambda-(1-e^{-2\lambda t})/(2\lambda^2))$，和上一章相同。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 非负区间上 $I$ 递增，闭集 $[v/2,\infty)$ 的上界为 $-I(v/2)$。开集 $(v/2,\infty)$ 是该事件的子集，由右连续性有相同速率下界。故 $t^{-1}\log\mathbb P(X_t/t\ge v/2)\to-\lambda(1-\sqrt3/2)$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 等于 $v$ 恰好要求从正速出发并保持无换向，概率为 $e^{-\lambda t}/2$；超出 $v$ 因速度上界不可能，概率为零。前者的对数速率是 $-\lambda$，后者为负无穷，分别与 $I(v)=\lambda$、$|w|>v$ 时 $I(w)=+\infty$ 一致。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 要求 $\psi'(\theta)=v/2$。由 $\psi'(\theta)=v^2\theta/\sqrt{\lambda^2+v^2\theta^2}$，可解得 $\theta=\lambda/(v\sqrt3)$。若目标为 $-v/2$ 则取负号。定理证明中的双侧 Chernoff 估计保证各自的倾斜平均速度向所选值集中。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 若把 $\lambda w^2/(2v^2)$ 越界用于 $w=v$，会估计出 $\lambda/2$，而无换向的精确概率指数代价是 $\lambda$。抛物线只在 $w/v$ 接近零时近似真函数；在前缘，更高阶项不能再忽略，且端点质量具体由无需换向的离散事件给出。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1。** 从正速度状态到负速度状态的单位时间平均概率流是 $a\pi_+$，反向是 $b\pi_-$；平衡使二者相等，再用和为一得到 $(b/(a+b),a/(a+b))$。代入数值，$u=3(1-4)/5=-9/5$，$D=4\cdot9\cdot4/5^3=144/125$，极限方差 $2D=288/125$。偏向负方向是因正速度比负速度更快换走，不是负向速度的绝对值更大。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2。** 记 $C_0=4c^2ab/s^2$。驻定协方差为 $C_0e^{-s|r-v|}$，故
$$
\operatorname{Var}X_t=2C_0\int_0^t(t-\tau)e^{-s\tau}\,d\tau
=2C_0\left(\frac{t}{s}-\frac{1-e^{-st}}{s^2}\right).
$$
对称性使平方区域可折成两块三角区域；上式的系数二来自这一步。除以 $t$ 后极限为 $2C_0/s=2D$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3。** 在（16.3）中常数项和根号项是偶函数，剩下两份相反的一次项，求差为 $dw/c$。数值上 $I(0)=5/2-2=1/2$、$I(c)=4$、$I(-c)=1$。正向前缘代价更大，对应从正速度出发一直没换向的指数衰减更快。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4。** 在 $w=u$ 时，$w/c=-d/s$，且 $s^2-d^2=4ab$，根号为 $2\sqrt{ab}/s$。代入（16.3），得到 $s/2-d^2/(2s)-2ab/s=0$。在 $|w|<c$ 求导两次得
$$
I''(w)=\frac{\sqrt{ab}}{c^2(1-(w/c)^2)^{3/2}},
$$
故 $I''(u)=s^3/(8c^2ab)=1/(2D)$，中心的二阶代价是 $(w-u)^2/(4D)$。这一值和极限高斯方差一致，但并不单独证明高斯极限。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5。** 指数分布的首次跳跃时间严格为正几乎处处，因而有一段非零时间花在负速度，时间平均不可能恰为 $c$。但对 $t>1$，让粒子在 $[0,1]$ 内跳到正速度，并且直到 $t$ 不再跳，其概率为
$$
\int_0^1 b e^{-bv}e^{-a(t-v)}\,dv
=e^{-at}b\int_0^1e^{(a-b)v}\,dv .
$$
这些轨迹的平均速度至少 $c-2c/t$，所以对足够大的 $t$ 落入任何包含 $c$ 的开邻域。该事件保留指数率 $-a$，即使确切端点的原子消失。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1。** 当 $k=0$，$M_k=Q,\ \psi(k)=0$，可取常向量 $h=\mathbf 1$，故 $Q_k=Q$。显式式子给 $r=s/2,\ q=-d/2$，于是 $r-q=a,\ r+q=b$。式（17.4）中指数是零、比值为一，路径律也未改变。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2。** 要使 $u_k=0$，必须 $q=0$，故 $k=d/(2c)$。于是 $r=\sqrt{ab}$，两跳率都为 $\sqrt{ab}$，新链的两边停留时间同律。原链的代价为 $I(0)=s/2-\sqrt{ab}=(\sqrt a-\sqrt b)^2/2$。它在不对称时严格为正，说明零平均速度在原链中不是平常行为。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3。** 令 $q/r=1/2$，联立 $r^2=q^2+ab$ 得 $q=\sqrt{ab}/\sqrt3$、$r=2\sqrt{ab}/\sqrt3$。因此 $a_k=\sqrt{ab}/\sqrt3,\ b_k=\sqrt{3ab}$，平衡正速度概率为 $b_k/(a_k+b_k)=3/4$。因为速度取相反且绝对值相同的两个值，要有正的平均速度，时间份额就应偏向正速度，而不是各占一半。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4。** 原路径密度是 $a e^{-av}e^{-b(t-v)}$，新路径密度是 $a_k e^{-a_kv}e^{-b_k(t-v)}$。比值的跳率部分为 $a_k/a=h_-/h_+$，正是末态负、初态正的因子。两个出发率差分别为 $a_k-a=\psi(k)-kc$、$b_k-b=\psi(k)+kc$。故停留部分的指数是
$$
-[\psi(k)-kc]v-[\psi(k)+kc](t-v)
=-\psi(k)t+kc(2v-t).
$$
由于位移 $X_t=cv-c(t-v)$，这个指数正好是式（17.4）的位移部分。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5。** 当 $m=w/c\uparrow1$，式（16.4）给 $k_w\to+\infty$，于是 $q\to+\infty$、$b_{k_w}=r+q\to+\infty$、$a_{k_w}=ab/(r+q)\to0$。每个有限 $k$ 下两跳率严格为正，平衡时负速度仍有正概率，故平均只能严格小于 $c$。原链达到精确的 $X_t/t=c$ 要求全程在正速度，在正方向初态权重为 $\pi_+$ 时事件概率为 $\pi_+e^{-at}$。这份端点概率不等于某一条有限参数的改权链所给的典型值。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

圆上任一点经整圆旋转得到全部点，均匀角度给归一化圆周测度，所以 $Q_{12}f=\int f\,d\sigma_2$，且 $Q_{12}^k=Q_{12}$ 对每个 $k\ge1$。此时总率一，故 (18.2) 化为 $P_tf=e^{-t}f+(1-e^{-t})\int f\,d\sigma_2$。对任意初始测度 $\nu_0$ 作期望可知 $\nu_t=e^{-t}\nu_0+(1-e^{-t})\sigma_2$；也可理解为尚未跳跃与至少跳了一次这两种情形。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

凡选到含 $i$ 的坐标对，旋转后该坐标的角度平均为零，因为正弦、余弦整周期积分均为零；其余坐标对保持 $v_i$。共有 $N-1$ 个含 $i$ 的对，每个在生成元中的率为 $1/(N-1)$，故 $\mathcal L_Nv_i=-v_i$，进而 $\mathbb E v_i(t)=e^{-t}\mathbb E v_i(0)$。总坐标和通常也随跳跃变化，其期望同样衰减；固定的只是平方和，不是第三章物理碰撞中的总动量。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

当 $N=3$，二阶松弛率为 $3/4$，初态平方值为 $(3,0,0)$。故
$$
 \mathbb E v_1(t)^2=1+2e^{-3t/4},\qquad
 \mathbb E v_2(t)^2=\mathbb E v_3(t)^2=1-e^{-3t/4}.
$$
总和恒三。初始 $M_4=9$，平衡值 $3N^2/(N+2)=27/5$，四阶率 $5/8$，因此 $\mathbb E M_4(v(t))=27/5+(18/5)e^{-5t/8}$。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

Cauchy–Schwarz 给 $N^2=(\sum_i v_i^2)^2\le N\sum_i v_i^4$，故 $M_4/N\ge1$；全部 $|v_i|=1$ 时取等。另一方面 $M_4\le(\sum_i v_i^2)^2=N^2$，所有能量集中在单一坐标时取等，所以 $M_4/N\le N$。对 $N\ge2$，$3N/(N+2)>1$ 且 $3N/(N+2)<N$，所以平衡期望在两界之间。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

令 $f=M_4-3N^2/(N+2)$。其平衡均值为零（由 (18.5) 对不变测度积分），且由练习 18.4 可知 $M_4$ 非常数，所以 $f$ 非零平方可积。式 (18.5) 给 $Kf=(N+2)f/[4(N-1)]$，故其 Rayleigh 商恰为 $(N+2)/(4(N-1))$，由下确界定义有 $0\le g_N\le (N+2)/(4(N-1))$，下界零来自 (18.3)。此例只提供一个上界，尚未控制与常数正交子空间内的全部其他模态，不能由单个特征值证明谱隙恰等于该数。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

代入 (19.2)，指数为零，归一常数为 $\Gamma(3/2)/(\Gamma(1)\sqrt{3\pi})=1/(2\sqrt3)$。故 $V_1$ 在 $[-\sqrt3,\sqrt3]$ 均匀，区间 $[-1,1]$ 的概率为 $1/\sqrt3$。直接积分得到
$$
 \mathbb E V_1^2=\frac1{\sqrt3}\int_0^{\sqrt3}x^2 dx=1,\qquad
 \mathbb E V_1^4=\frac1{\sqrt3}\int_0^{\sqrt3}x^4 dx=\frac95 .
$$
后者等于 (19.3) 的 $3N/(N+2)$ 在 $N=3$ 的值。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

此时指数 $(4-2-2)/2=0$，密度常数为 $\Gamma(2)/[\Gamma(1)(4\pi)]=1/(4\pi)$，支撑为半径二的圆盘内部。半径一以内的概率等于面积比 $\pi/(4\pi)=1/4$。因为联合密度的支撑是圆盘而非两个边缘区间的直积，坐标不独立。具体地，每个坐标落在 $(3/2,2)$ 的边缘概率都严格正，但二者同时落在该区间时平方和大于 $9/2>4$，实际联合概率为零。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

$r=3$，第一种分子的双阶乘因子是 $5!!=15$，第二种是 $3!!1!!=3$，故
$$
 \mathbb E V_1^6=\frac{15N^2}{(N+2)(N+4)},\qquad
 \mathbb E V_1^4V_2^2=\frac{3N^2}{(N+2)(N+4)}.
$$
固定坐标极限的矩应为独立标准高斯的 $15$ 和 $3\cdot1=3$，直接令 $N$ 趋无穷也恰得这两个数。另由 $\sum_i V_i^2=N$ 乘 $V_1^4$ 并取期望，要求
$$
 \mathbb E V_1^6+(N-1)\mathbb E V_1^4V_2^2=N\mathbb E V_1^4 .
$$
将两矩代入，左侧为 $3N^2(5+N-1)/[(N+2)(N+4)]=3N^2/(N+2)$，右侧也由四阶矩为 $3N^2/(N+2)$，恒等成立。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

共有 $k$ 项相同方差及 $k(k-1)$ 个有序异坐标协方差项。利用 (19.4) 得
$$
 \operatorname{Var}\left(\sum_{i=1}^kV_i^2\right)
  =\frac{2k(N-1)-2k(k-1)}{N+2}
  =\frac{2k(N-k)}{N+2}.
$$
若 $k=N$，结果零对应总和恒为 $N$。若 $k$ 固定而 $N\to\infty$，结果趋于 $2k$，恰是 $k$ 个独立标准正态平方的和的方差。这说明有限维负相关虽然单对量小，却会在所有坐标求和时消除全部总能量涨落。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

选有界可测函数 $\psi(v)=\mathbf1_{\{|v|\le1\}}$，经验均值正是所求比例。推论 19.4 给其均方收敛于 $\mathbb P(|G_1|\le1)=2\Phi(1)-1$，其中 $\Phi$ 为标准正态分布函数。由 Chebyshev 不等式也有概率收敛。指标函数在两端点不连续，但本章证明用的是总变差收敛；对任意有界可测函数，期望误差仍随总变差距离趋零，所以不需要函数连续。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** 对 $\varphi(x)=x$，$m_\varphi=0,k_\varphi=\mathbb E G=0$，所以 $\Sigma_\varphi=\operatorname{Var}G=1$。经验速度均值未被能量约束直接固定。对 $\varphi(x)=x^2$，$m_\varphi=1,k_\varphi=2\mathbb E G^2=2$，故
$$
 \Sigma_\varphi=\operatorname{Var}(G^2)-2^2/2=2-2=0 .
$$
这与能量球上 $A_N(x^2)=N^{-1}\sum_i V_i^2=1$ 恒成立一致，经验平方的中心化涨落甚至在每个有限 $N$ 就为零。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** $\varphi(x)=x^3$ 时 $m=0$，$k=3\mathbb E G^3=0$（奇数阶矩为零）。标准正态的六阶矩为15，所以 $\operatorname{Var}(G^3)=15$，中心极限为
$$
 \sqrt N\,N^{-1}\sum_iV_i^3\xrightarrow{\mathrm d}\mathcal N(0,15).
$$
独立标准高斯的经验三阶矩具有相同极限，因为三阶观测与能量方向 $G^2-1$ 的协方差为零。该结果仅说明这个观测的极限方差不变，并不意味整个有限球面样本的联合分布是独立分布。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** $m=3,k=12$，由 (20.3) 得中心化修正变量
$$
 G^4-3-6(G^2-1)=G^4-6G^2+3.
$$
其均值为 $3-6+3=0$。平方展开并代入高斯偶次矩，
$$
 \mathbb E(G^8-12G^6+42G^4-36G^2+9)
 =105-180+126-36+9=24.
$$
因此能量固定使四阶经验统计的中心极限方差由独立样本的 $\operatorname{Var}(G^4)=96$ 降到24，恰减去了 $k^2/2=72$。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** 两个观测都是奇函数，均值零，并且乘能量方向 $G^2-1$ 后仍然是奇函数，所以 $k_{\varphi_1}=k_{\varphi_2}=0$。未约束下的协方差分别由 $\mathbb E G^2=1$、$\mathbb E G^6=15$、$\mathbb E G^4=3$ 给出：
$$
 \Sigma=\begin{pmatrix}1&3\\3&15\end{pmatrix}.
$$
因两观测在能量方向的投影都为零，(20.4) 中的全部修正项都消失。由推论20.2，这是联合中心正态的协方差矩阵。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** $\varphi(x)=x^2-1+cx^4$ 的标准高斯均值为 $3c$，$k=2+12c$。对任意球面样本，
$$
 A_N(\varphi)=N^{-1}\sum_i(V_i^2-1)+cN^{-1}\sum_iV_i^4
 =cN^{-1}\sum_iV_i^4.
$$
因此原观测添加能量中心项不会改变任何一个有限样本的经验均值，中心极限方差为 $24c^2$。也可核对 (20.3) 的修正变量：
$$
 \varphi(G)-3c-(1+6c)(G^2-1)
 =c(G^4-6G^2+3).
$$
它的方差同样为 $24c^2$。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** 各坐标平均为零，对角方差为一，不同坐标协方差为 $-1/(4-1)=-1/3$。因此协方差矩阵为
$$
 \begin{pmatrix}
 1&-1/3&-1/3&-1/3\\
 -1/3&1&-1/3&-1/3\\
 -1/3&-1/3&1&-1/3\\
 -1/3&-1/3&-1/3&1
 \end{pmatrix}
 =\frac43\left(I-\frac14\mathbf1\mathbf1^{\mathsf T}\right).
$$
每行的元素和为 $1-3\cdot(1/3)=0$，因此乘全一向量得到零。这正对应总速度恒为零、沿该方向没有涨落；超平面中的三个正交方向的特征值为 $4/3$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** 对 $\varphi(x)=x$，有 $m=0,l=1,k=0$，故 $\widetilde\Sigma=1-1=0$。对 $\varphi(x)=x^2$，有 $m=1,l=2\mathbb E G=0,k=2\mathbb E G^2=2$，故
$$
 \widetilde\Sigma=\operatorname{Var}(G^2)-0-2^2/2=2-2=0.
$$
有限样本上，总和固定给 $N^{-1}\sum_i V_i=0$，总平方和固定给 $N^{-1}\sum_iV_i^2=1$，二者的中心化经验观测都恒为零。这印证了两个约束方向的极限方差必须为零。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 对立方观测，$m=0,l=3,k=0$，双约束修正变量为 $G^3-3G$。其均值为零，方差为
$$
 \mathbb E(G^6-6G^4+9G^2)=15-18+9=6.
$$
只固定能量时，因为 $k=0$，能量方向无投影，中心极限方差仍为十五；额外的总速度约束删去 $l^2=9$ 后才得到六。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** 两个多项式的均值均为零：三阶为奇函数，四阶观测的均值为 $3-6+3=0$。$\varphi_1=G^3-3G$ 与 $G$ 的内积为 $3-3=0$，与 $G^2-1$ 的内积因奇偶性为零。$\varphi_2=G^4-6G^2+3$ 与 $G$ 的内积因奇偶性为零，与 $G^2-1$ 的内积为 $15-7\cdot3+9-3=0$。故双约束对它们没有新增投影项。前两题及第20章习题计算过其方差分别为六和二十四；由于一奇一偶，二者乘积的高斯期望为零。联合中心极限协方差为
$$
 \widetilde\Sigma=\operatorname{diag}(6,24).
$$
极限正态的两个坐标不相关亦独立，但有限 $N$ 的两经验观测未必独立。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** $m=\mathbb E(G^2+G^3)=1$；$\varphi'(G)=2G+3G^2$，所以 $l=3$，$k=2$。原方差由奇偶性无交叉协方差，为 $\operatorname{Var}(G^2)+\operatorname{Var}(G^3)=2+15=17$。双约束方差为
$$
 17-3^2-2^2/2=6,
$$
而只固定能量时方差为 $17-2^2/2=15$。在两个模型上，经验平方恒为一，所以以极限均值一为中心后只剩经验立方；双约束相对单能量约束额外删除了立方观测在 $G$ 方向上的投影 $3G$，方差因此再减少九。

</div>

## 第二十二章　能量球面的增长维边际及高斯近似的比例极限

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

$N-k=980>2$，由定理直接得

$$
d_{\rm TV}\le1-\sqrt{980/1000}\exp(-13/5880)
=1-\sqrt{49/50}\exp(-13/5880).
$$

此时 $m=k/2=10$，最大点 $t_*=m+1=11$。因 $t=|x|^2/2$，似然比最大值在平方半径为 $22$ 的球面上取得。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

若 $k=\lfloor N^{3/4}\rfloor$，则 $k/N=O(N^{-1/4})$ 且 $(N-k)^{-1}=O(N^{-1})$，显式上界为 $O(N^{-1/4})\to0$。若改为 $k=\lfloor N/2\rfloor$，则 $k/N\to1/2$，上界的首项趋向 $1-1/\sqrt2$ 而非零，已经不能推出收敛。定理22.2 进一步给出真正的极限为两种不同方差正态之间的总变差，严格为正。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

$\lambda=1-\alpha=1/2$。密度比为 $\sqrt2 e^{-z^2/2}$，与一相交时 $z^2=\log2$，所以交点为 $z=\pm\sqrt{\log2}$。较窄的正态在两交点间密度较大，故极限等于

$$
2\left[\Phi(\sqrt{2\log2})-\Phi(\sqrt{\log2})\right]>0.
$$

严格不等式来自 $\Phi$ 严格递增。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

记 $B=T/n$，其密度为 $x^{m-1}(1-x)^{b-1}/\mathrm B(m,b)$。利用 $\mathrm B(m,b)=\Gamma(m)\Gamma(b)/\Gamma(m+b)$ 和 Gamma 递推，得

$$
\mathbb E B=\frac{\mathrm B(m+1,b)}{\mathrm B(m,b)}=\frac mn,\qquad
\mathbb E B^2=\frac{m(m+1)}{n(n+1)}.
$$

所以 $\operatorname{Var}B=mb/[n^2(n+1)]$，乘回 $n$ 得 $\mathbb E T=m$、$\operatorname{Var}T=mb/(n+1)$。若 $k=N-\lfloor\sqrt N\rfloor$，则 $b=\lfloor\sqrt N\rfloor/2$、$n=N/2$，从而 $\operatorname{Var}_P(Z_N)=b/(n+1)\sim N^{-1/2}$，而高斯一侧始终为一。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

对非负实数逐点有 $|f-g|=f+g-2\min(f,g)$。积分并使用两密度的总积分均为一，得所需表达式。若 $f\le Mg$ 且 $M\ge1$，则 $f/M\le g$ 也不超过 $f$，故 $\min(f,g)\ge f/M$，积分即得 $d_{\rm TV}\le1-1/M$。

取 $g(x)=1$（$0\le x\le1$），$f(x)=M\mathbf1_{[0,1/M]}(x)$。二者均为概率密度且满足 $f\le Mg$，交集处 $\min(f,g)=1$，其余处为零，故 $\int\min(f,g)=1/M$。等号达到，即单凭比值上界不能给出更小的普遍总变差界。

</div>

## 第二十三章　分块能量的 Dirichlet 分布与向量涨落

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

形状参数为 $(1,2,3)$，总参数为六。由于 $\Gamma(6)=120$、$\Gamma(1)\Gamma(2)\Gamma(3)=2$，密度为

$$
f(x,y)=60y(1-x-y)^2,\qquad x>0,y>0,x+y<1.
$$

积分时先固定 $y$，将 $x$ 从零积分到 $1-y$，得到 $60y(1-y)^3/3=20y(1-y)^3$。再对 $0<y<1$ 积分，值为 $20\mathrm B(2,4)=20(1!\,3!)/5!=1$，密度归一。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

均值为 $(2,4,6)$。比例向量 $\beta=(1/6,1/3,1/2)$、系数 $2N^2/(N+2)=144/7$，因此

$$
\operatorname{Cov}(E)=\frac17
\begin{pmatrix}
20&-8&-12\\
-8&32&-24\\
-12&-24&36
\end{pmatrix}.
$$

三行的和分别为 $20-8-12=0,\ -8+32-24=0,\ -12-24+36=0$，与总能量固定一致。方差 $\operatorname{Var}(E_1-E_2)=(20+32-2(-8))/7=68/7$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

原参数为 $(1,2,1,4)$。令 $W=P_1+P_2$，$Z=P_1/(P_1+P_2)$，$Q=P_3/(P_3+P_4)$。总参数合为 $3,5$，因此

$$
W\sim\operatorname{Beta}(3,5),\quad
Z\sim\operatorname{Beta}(1,2),\quad
Q\sim\operatorname{Beta}(1,4),
$$

三者由分级独立拆分命题相互独立。$P_1=WZ$，故 $\mathbb EP_1=(3/8)(1/3)=1/8$，也等于第一块的维数除以总维数 $2/16$。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

带入 $\beta^*=(1/4,1/4,1/2)$，

$$
\Sigma=\frac18
\begin{pmatrix}
3&-1&-2\\
-1&3&-2\\
-2&-2&4
\end{pmatrix}.
$$

向量 $(1,1,1)$、$(1,-1,0)$、$(1,1,-2)$ 两两正交，逐一乘上矩阵，得到本征值 $0,1/2,3/4$。零空间是全一方向。前两个块标准化比例差对应向量 $(1,-1,0)$，其极限方差为 $(1/2)\|(1,-1,0)\|^2=1$。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

实际比例满足 $\beta_1(N)=1/2+N^{-1/4}+O(N^{-1})\to1/2$。定理23.4 给出 $\sqrt N(P_1-\beta_1(N))$ 依分布趋于中心方差 $2(1/2)(1/2)=1/2$ 的正态。这个序列因而是紧的。若改以 $1/2$ 为中心，

$$
\sqrt N(P_1-1/2)
=\sqrt N(P_1-\beta_1(N))+N^{1/4}+O(N^{-1/2}).
$$

第一项依概率有界，第二项趋于正无穷，所以其和依概率趋于正无穷。具体地，对任意固定 $M$，事件该和不超过 $M$ 会要求第一项小于一个趋于负无穷的阈值，概率由紧性趋零。由此可知仅有比例收敛不能无条件替换涨落中心。

</div>

## 第二十四章

[返回第二十四章习题](24_sphere_block_energy_large_deviations.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 由 (24.4)，$I_{1/2}(w)=\frac14\log[1/(4w(1-w))]$，所以 $I_{1/2}(1/4)=I_{1/2}(3/4)=\frac14\log(4/3)$。右尾用 (24.6)，左尾对补组 $1-W_N$ 应用同式；两边的 $N^{-1}\log$ 极限都等于 $-\tfrac14\log(4/3)$。有限 $N$ 两个尾概率只有在两个组的维数恰好相等时才必由对称性相等。按 (24.7) 的二次式计算，偏差向量是 $(1/4,-1/4)$ 或其负，代价为 $1/16$，小于精确的 $\frac14\log(4/3)$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 记 $G_\delta$ 为以 $x$ 为中心的相对开球，$F_\delta$ 为相应闭球。若 $\delta$ 足够小，$F_\delta\subset\Delta^\circ$，$I_\beta$ 在其上连续。每个 $F_\delta$ 中的点可沿与 $x$ 的连线用 $G_\delta$ 中的点逼近，因而 $\inf_{F_\delta} I_\beta=\inf_{G_\delta} I_\beta$。以闭球控制开球概率的上界，再用开球自身的下界，可见内层极限存在，值为 $-\inf_{G_\delta}I_\beta$。由 $I_\beta$ 在 $x$ 的连续性，令 $\delta\downarrow0$ 后该值趋于 $-I_\beta(x)$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 由 $\min w_j<s<\max w_j$，可以先放一点严格正质量到每个坐标上，再把剩余质量在一个最小权与一个最大权坐标间分配，以取得读数 $s$。取最初的每坐标正质量充分小，两个端点间的剩余可调区间仍包含 $s$；故约束内有内点。可行集紧，且代价在边界发散；有限值的次水平集紧，最小值在内部取到。Hessian 在正正交象限中为 $\operatorname{diag}(\beta_j/(2x_j^2))$，处处正定，故约束的凸集合上严格凸，最优唯一。约束梯度是独立的 $\mathbf 1$ 与 $(w_j)_j$，所以驻点满足 $\beta_j/x_j=\lambda+\mu w_j$（吸收常数二到乘子）。乘上 $x_j$ 后求和得 $1=\lambda+\mu s$。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 组总基准比例为 $b=1/2$，组内基准比例为 $(1/3,2/3)$。唯一最优分配为 $(w/3,2w/3)$。强制平分时，补组只有一个分量，不增代价；由 (24.5)，多出来的是
$$
        \frac14\left[\frac13\log\frac23+\frac23\log\frac43\right]>0.
$$
严格正性来自两个组内分布不同；该额外代价与 $w\in(0,1)$ 无关。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 写 $D=\operatorname{diag}(\beta_1,\ldots,\beta_{p-1})$，$a=(\beta_1,\ldots,\beta_{p-1})^\mathsf T$，$\mathbf 1$ 为同维全一向量。由 $z_p=-\mathbf 1^\mathsf T z$，Hessian 为
$$
             H=\tfrac12(D^{-1}+\beta_p^{-1}\mathbf 1\mathbf 1^\mathsf T).
$$
令 $C=2(D-aa^\mathsf T)$。用 $D^{-1}a=\mathbf 1$、$\mathbf 1^\mathsf T D=a^\mathsf T$、$\mathbf 1^\mathsf T a=1-\beta_p$，直接相乘：
$$
     HC=I-\mathbf 1 a^\mathsf T+
                \beta_p^{-1}\mathbf 1[a^\mathsf T-(1-\beta_p)a^\mathsf T]=I.
$$
所以 $C=H^{-1}$；它恰为中心极限协方差去掉最后一行和一列后的矩阵。不能在全 $p$ 维空间里对退化协方差直接取逆。

</div>

## 第二十五章

[返回第二十五章习题](25_rare_block_energy_conditioning_and_endpoint_fluctuations.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** 现在 $\psi_N'(c)\to (b-c)/(2c(1-c))=:\kappa_{\rm L}>0$。改用密度比 $R_N(u)=f_N(c-u/N)/f_N(c)$，在 $0\le u<Nc$ 内由凹性有 $R_N(u)\le e^{-(\kappa_{\rm L}/2)u}$，其余补零；每个固定 $u$ 的极限是 $e^{-\kappa_{\rm L}u}$。所以归一化后趋于 $\operatorname{Exp}(\kappa_{\rm L})$，且 $\Pr(W_N\le c)=f_N(c)/(N\kappa_{\rm L})(1+o(1))$。也可直接对 $1-W_N$ 用定理 25.1，此时基准比例与阈值均取补数。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 在定理 25.1 的证明中以 $c_N$ 代 $c$。所有 $c_N$ 最终在 $(b,1)$ 内的某个紧小区间上，且 $\psi_N'(c_N)\to-\kappa$。对 $u$ 固定，中值点 $c_N+\xi u/N$ 仍趋于 $c$，凹性给同一个指数主导。故在 $W_N\ge c_N$ 条件下，$N(W_N-c_N)$ 收敛到原速率 $\kappa$ 的指数分布；边界密度必须用 $f_N(c_N)$，即 $\Pr(W_N\ge c_N)=f_N(c_N)/(N\kappa)(1+o(1))$。只知 $c_N-c\to0$ 时，不能擅自把两个密度值换成相对等价。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** $W_N=P_1$；让 $Z_j=P_j/(1-P_1)$（$j>1$），用 $v_{j,N}=\beta_{j,N}/(1-b_N)$ 作中心。由精确分级独立性，给定 $P_1\ge c$ 后，条件向量
$$
           \big(N(P_1-c),\sqrt N(Z-v_N)\big)
$$
趋于相互独立的 $\operatorname{Exp}(\kappa)$ 和均值为零、协方差
$\frac{2}{1-b}(\operatorname{diag}(v)-vv^\mathsf T)$ 的正态向量。第一个分量的紧性给 $\sqrt N(P_1-c)\to0$ 依概率；没有单独的组内方向能为第一块贡献中心极限波动。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 第一个比值就是 $\Pr(N(W_N-c)\ge v\mid W_N\ge c)$，由定理 25.1 趋于 $e^{-\kappa v}$。当余量为固定的 $\delta>0$ 时，分别对 $c+\delta$ 和 $c$ 使用 (24.6)，相减得所求极限 $I_b(c)-I_b(c+\delta)<0$。因此固定余量的事件相对概率指数小，而在 $1/N$ 尺度才保留非平凡的比例。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** $W_N$ 的 Beta 参数为 $(1,q_N)$，$q_N=(N-2)/2>0$；密度为 $q_N(1-w)^{q_N-1}$，积分得 $\Pr(W_N\ge c)=(1-c)^{q_N}$。对固定的 $u\ge0$，条件生存函数是
$$
    \left(1-\frac{u}{N(1-c)}\right)^{q_N}
                  \longrightarrow e^{-u/[2(1-c)]},
$$
当 $c+u/N>1$ 时分子概率为零。故极限为速率 $1/[2(1-c)]$ 的指数分布。本例前组维数不增长，可利用恰好为一的形状参数直接计算；正文那些组内中心极限及边界代价结论要求宏观维数比例为正，不能由此一例替所有退化比例情形放宽假设。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1　解。** 此时 $\mathcal L_0=-\mathsf I+P$，在常数速度子空间为零、在速度均值为零的子空间为负单位算子。因此
$$
  g(t)=Pg_0+e^{-t}(\mathsf I-P)g_0,\qquad
  \operatorname{spec}(\mathcal L_0)=\{0,-1\}.
$$
碰撞保留原有密度；剩下的速度形状按 $e^{-t}$ 退去。$-1$ 虽有无限重数，但没有整条竖线，后者来自非零波数的连续速度相位。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2　解。** 直接算得
$$
 \Re F_{\rm res}(a+ib,q)=\int\frac{a}{a^2+(b+qw)^2}\,d\gamma(w)<0,
$$
故这半平面的速度本征方程不可能成立。在 $q>0$ 时，$e^{|a|t}$ 的增长被 $e^{-q^2t^2/2}$ 压住，时间积分仍有限；可是逐速度将 $(s+iqw)^{-1}$ 改写为 $\int_0^\infty e^{-(s+iqw)t}dt$ 这一步已经失效，因为后者不是收敛的积分。在实 $a<0$ 时，时间被积项还为正，直接显示两个值不同。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3　解。** 矩阵为
$$
 \begin{pmatrix}-1/2-iq&1/2\\1/2&-1/2+iq\end{pmatrix},
 \qquad
 \lambda_\pm=-1/2\pm\sqrt{1/4-q^2}.
$$
慢支 $\lambda_+=-q^2-q^4+O(q^6)$，无量纲二阶扩散系数与高斯相同，四阶符号相反。$q=1/2$ 时两根合起来，$q>1/2$ 时成为共轭复数；它们仍是有限维矩阵的本征值，与高斯模型中离散模退出连续谱的机制不同。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4　解。** 写 $u=q^2$，时间积分的有限阶展开是
$$
 F(s,q)=s^{-1}-u s^{-3}+3u^2s^{-5}-15u^3s^{-7}+O(u^4).
$$
代 $s=1-u+u^2+c u^3+O(u^4)$：四项的 $u^3$ 系数依次为 $-1-c,-3,15,-15$，合为 $-4-c$，所以 $c=-4$。这个计算只在实 $q$ 上用 Taylor 余项（对实 $u\ge0$ 有有限阶余项界）和光滑隐函数定理。若允许复 $q$ 有负的 $\Re(q^2)$，尾部的 Gaussian 阻尼可能变成增长，不能把同一支配论证原样搬过去。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5　解。** 写 $J_\epsilon=(w_0-\epsilon,w_0+\epsilon)$。常数速度分量的范数是 $\sqrt{\gamma(J_\epsilon)}$；乘子 $(1+iqw_0)-(1+iqw)$ 的作用范数不超过 $q\epsilon$，故误差为 $O(\sqrt\epsilon)$。事实上两项分别为实、纯虚，平方范数恰相加，所以高斯密度在 $w_0$ 处为正时，首项是 $\sqrt{2\gamma'(w_0)\epsilon}$，其中 $\gamma'(w_0)$ 表示相对于 Lebesgue 测度的密度。每个 $\epsilon$ 的投影项非零，而且若真有该线上本征向量，非零平均会迫使速度形状出现不可平方积分的一阶极点。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1　解。** 此时 $F(0,q_*)=1$、$S=0$，$\Lambda=-1$。均值为
$$
 m_{q_*}=\int_0^\infty t e^{-q_*^2t^2/2}\,dt
        =1/q_*^2=2/\pi .
$$
由定理 27.1，$\rho(t)\sim(\pi/2)e^{-t}$。上一章已经验证位于直线 $\operatorname{Re}\lambda=-1$ 的点没有 $L^2(\gamma)$ 本征向量，而不是说没有任何具体输出能显示同样的衰减率。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2　解。** 在 $q=q_*$，由 $F(0,q)=q_*/q$ 得 $F_q=-1/q_*$；另一偏导 $F_s=-\int_0^\infty t e^{-q_*^2t^2/2}dt=-1/q_*^2$。于是 $S'=-F_q/F_s=-q_*$。从下方趋近，$S(q)\sim q_*(q_*-q)$ 且 $m_q\to1/q_*^2$，故 $1/(S m_q)\sim q_*/(q_*-q)$。相反，常数速度初值的密度投影 $\langle1,\Pi_q1\rangle=1/m_q$ 趋于 $q_*^2$，保持有限。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3　解。** 写 $s=a+ib$，三角不等式给 $|\int e^{-at-q^2t^2/2}e^{-ibt}dt|\le\int e^{-at-q^2t^2/2}dt$。若等号成立，单位模相位必须在核的支撑上几乎处处相同；该核在正半轴严格为正且 $e^{-ibt}$ 连续，所以只有 $b=0$ 能满足。实函数 $F(a,q)$ 严格递减，故 $a>S(q)$ 时已有 $F(a,q)<1$；$a=S(q)$ 时只有 $b=0$ 才可能达到一。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4　解。** 微分特征函数 $\int e^{-iaw}d\gamma(w)=e^{-a^2/2}$ 给 $\int w e^{-iaw}d\gamma=-ia e^{-a^2/2}$。故 $b_{g_0}(t)=-i q t K_q(t)$，倾斜后的源是 $h(t)=-i q t k_q(t)$。解为 $h*U_q$，对虚部用关键更新定理（其绝对值快速衰减、直接 Riemann 可积），得极限 $\int h/m_q=-iq$。这里研究的是一个复空间 Fourier 模；物理实场中反号波数的系数还会给出复共轭，不违反密度是实数的要求。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5　解。** 特征函数二次微分给 $\int w^2e^{-iaw}d\gamma=(1-a^2)e^{-a^2/2}$，故倾斜源 $h(t)=(1-q^2t^2)k_q(t)$。因
$$
 (t k_q(t))'=(1-S(q)t-q^2t^2)k_q(t)
$$
两端的 $t k_q(t)$ 都为零，故 $\int_0^\infty h=S(q)m_q$。有符号的 $h$ 可拆成两个直接 Riemann 可积的非负函数，分别对 $h*U_q$ 应用关键更新定理，得倾斜密度极限 $S(q)$。在临界点 $S(q)=0$，这只说明 $\rho(t)=o(e^{\Lambda(q)t})$，不能定出下一项衰减率或渐近振幅。

</div>

## 第二十八章

[返回第二十八章](28_free_transport_phase_mixing_and_reversible_rephasing.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

两个平移叠加为 $x-tv-sv=x-(t+s)v$，所以 $S(t)S(s)=S(t+s)$。对每个 $v$ 用周期位置积分换变量，可知 $S(t)$ 保持 $L^2$ 内积，且 $S(-t)$ 是逆，故为酉算子。若在 $T$ 反号，反号算子 $Rf(x,v)=f(x,-v)$ 满足 $RS(T)=S(-T)R$。整个过程是 $S(T)RS(T)f_{\mathrm{in}}=Rf_{\mathrm{in}}$：空间位置与初态对应，速度是初始速度的相反数。若再反一次速度，才在全相空间精确回到初态。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

$f_k(t,v)=e^{-iktv}M_\sigma$，故 $\partial_v f_k=e^{-iktv}(M_\sigma'-iktM_\sigma)$。实部和虚部正交给
$$
 \|\partial_v f_k(t)\|_2^2
 =\|M_\sigma'\|_2^2+k^2t^2\|M_\sigma\|_2^2
 =\frac{1/(2\sigma^2)+k^2t^2}{2\sqrt\pi\,\sigma}.
$$
最后用 $M_\sigma'=-vM_\sigma/\sigma^2$，$M_\sigma^2/\|M_\sigma\|_2^2$ 的方差为 $\sigma^2/2$。另一方面速度积分给 $\rho_k(t)=e^{-\sigma^2 k^2t^2/2}$。导数看到的是速度相位越来越陡，而积分将不同相位相消；未碰撞振幅的模在各速度上始终不变。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

$g_a$ 等于两个独立的 $[-a/2,a/2]$ 上的均匀密度的卷积，两区间相交的长度是 $(a-|v|)_+$，正好给 $a^{-1}(1-|v|/a)_+$。其 Fourier 变换是两个相同因素的乘积，于是
$$
 \rho_k(t)/\rho_k(0)=\left(\frac{\sin(akt/2)}{akt/2}\right)^2
$$
（在非零的初始模系数乘 $g_a$ 的情形，零参数处按连续延拓取 $1$）。卷积在速度端点上使密度从跳变改为连续，因而频谱多一个衰减因子，包络成为 $O((|k|t)^{-2})$。系数中的尖点只限制了进一步的光滑性，不妨碍这次多衰减一阶。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

由 Cauchy–Schwarz，$1_{[-R,R]}f_{\mathrm{in},k}\in L^1$ 且范数不超过 $\sqrt{2R}\,\|f_{\mathrm{in},k}\|_2$。窗口观察是该函数的 Fourier 变换在 $\eta=kt$ 的值，故由 Riemann–Lebesgue 引理趋于零。这个估计随 $R$ 增大给不了统一的可积性。例如 $(1+|v|)^{-3/4}$ 在 $L^2$ 却不在 $L^1$，乘上模为一的相位也不改变其绝对值。全速度积分若以 Lebesgue 意义读取，并不能对这类初态直接定义；不能擅自用一个振荡广义积分替代实际的粒子数。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

两种初态的空间密度都为 $1+\delta e^{-\sigma^2 k^2T^2/2}\cos(kx)$。有 $+vT$ 的一种在 $t=T$ 给 $1+\delta\cos(kx)$；有 $-vT$ 的一种由 (28.1) 变成相位 $k(x-2vT)$，所以给 $1+\delta e^{-2\sigma^2 k^2T^2}\cos(kx)$。对 $k\neq0,\ \delta\neq0,\ \sigma>0,\ T>0$，两者不同。自由输运演化需要知道初态速度和位置的关联，只有初始空间边缘不够。

</div>

## 第二十九章

[返回第二十九章](29_kinetic_velocity_diffusion_sharp_enhanced_decay.md#习题)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

链式法则给 $\partial_t g=(\partial_tf+v\partial_x f)(t,x+tv,v)$，且
$(\partial_v-t\partial_x)g=(\partial_v f)(t,x+tv,v)$。故
$$
 \partial_t g=\nu(\partial_v-t\partial_x)^2 g,\qquad
 \partial_t\widehat g_k(t,\xi)=-\nu(\xi-kt)^2\widehat g_k(t,\xi).
$$
固定 $\xi$ 的时间积分给初值 $\widehat{f_{\mathrm{in},k}}(\xi)$ 乘上
$\exp[-\nu(t\xi^2-kt^2\xi+k^2t^3/3)]$。而 $\widehat f_k(t,\eta)=\widehat g_k(t,\eta+kt)$，代回 $\xi=\eta+kt$ 后正好得到 (29.4)，而不是 $\widehat{f_{\mathrm{in},k}}(\eta-kt)$。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

在该支撑上 $\eta=\eta_{\mathrm{in}}-kt$，所以 $|\eta+kt/2|\le a$。按 (29.4) 的配平方形式，乘数至少为 $e^{-\nu k^2t^3/12-\nu t a^2}$。在 $L^2$ 中取范数，输入平移是等距，因而得到该下界。若 $t>0,\nu>0$，最大值只在单点 $\eta=-kt/2$ 取得；非零 $L^2$ 函数的支撑不可能缩到零测集。因此最坏范数虽可被极窄的频带逼近，却不能由某个普通非零 $L^2$ 数据恰好取等。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

初始 Fourier 变换是 $\exp[-\sigma^2(\eta-kT)^2/2]$。代入速度积分式 (29.6)，
$$
 \rho_k(t)=\exp[-\nu k^2t^3/3-\sigma^2 k^2(t-T)^2/2],
 \qquad
 \rho_k(T)=\exp[-\nu k^2T^3/3].
$$
最大值应最小化指数的正量。其导数在 $t\ge0$ 是 $k^2[\nu t^2+\sigma^2(t-T)]$，严格递增，由负变正，唯一零点为
$$
 t_{\mathrm{peak}}=\frac{2T}{1+\sqrt{1+4\nu T/\sigma^2}}.
$$
对于 $\nu>0$ 它严格小于 $T$：扩散损失累积，使得较早一点、还没有完全对齐的观测反而更强。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

由 (29.7)，联立正态的回归系数为 $\nu t^2/(2\nu t)=t/2$，故
$$
 \mathbb E(X_t\mid V_t)=x_0+v_0t+\frac t2(V_t-v_0),\qquad
 \operatorname{Var}(X_t\mid V_t)=\frac{2\nu t^3}{3}-\frac{(\nu t^2)^2}{2\nu t}
 =\frac{\nu t^3}{6} .
$$
独立验证可把位置噪声减去 $t/2$ 倍速度噪声；余项与速度噪声协方差为零，联立正态下即独立。只给初始点、不知末态速度时，位置方差是 $2\nu t^3/3$，为条件方差的四倍。取模之后的位置不再直接服从实线正态，但各整数 Fourier 特征值保持相同。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

令初态不依赖于 $x$，在速度 Fourier 域选归一化的窄带函数，支撑在 $|\eta|\le a$。由 (29.4) 的 $k=0$ 情形，时刻 $T$ 的范数至少为 $e^{-\nu T a^2}$，取 $a$ 任意小时可接近 $1$。但是对一份固定的 $L^2$ 初态，乘子 $e^{-\nu t\eta^2}$ 对几乎处处 $\eta$ 趋零，且其模不超过一；支配收敛给全范数趋零。前者可随 $T$ 换一份更窄的初态，后者不能换，故没有矛盾。

</div>
<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1　解。** 两个确定性随机积分核为 $\sqrt{2\gamma}e^{-\gamma s}$ 和 $\sqrt{2\gamma}(1-e^{-\gamma s})/\gamma$（把积分时间反向后同样给协方差）。各自平方与乘积积分得 $C_{vv}=1-r^2$、$C_{xv}=2[(1-r)/\gamma-(1-r^2)/(2\gamma)]=(1-r)^2/\gamma$ 及 $C_{xx}=2[t-2(1-r)/\gamma+(1-r^2)/(2\gamma)]/\gamma$。在 $\gamma t\to0$，由积分中 $1-e^{-\gamma s}=\gamma s+O(\gamma^2s^2)$ 得 $C_{vv}=2\gamma t+O(\gamma^2t^2)$，$C_{xv}=\gamma t^2+O(\gamma^2t^3)$，$C_{xx}=2\gamma t^3/3+O(\gamma^2t^4)$。位移是速度的时间积分，速度噪声需要积累后才影响位移，故三次方而非一次方。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2　解。** $C_{xv}/C_{vv}=(1-r)/[\gamma(1+r)]$，与 $B-rC_{xv}/C_{vv}$ 相等，记为 $d_t$，条件均值便为 $d_t(v+w)$。条件方差乘 $\gamma^2$ 后是 $2\gamma t-3+4r-r^2-(1-r)^3/(1+r)=2\gamma t-4(1-r)/(1+r)$。利用 $(1-r)/(1+r)=\tanh(\gamma t/2)$ 得 $D_t$。短时 $d_t=t/2+O(\gamma^2t^3)$，$D_t=\gamma t^3/6+O(\gamma^3t^5)$；给定末速度使剩余位移方差的首项小于无该条件时的 $2\gamma t^3/3$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3　解。** 取 $g(v)=e^{-ikd_t v}$，则 $M_{kd_t}g=1$、$Q_t1=1$，输出 $e^{-k^2D_t/2}e^{ikd_t v}$ 的范数恰为标量。反向若归一化 $g$ 达到上界，置 $h=M_{kd_t}g$，必须有 $\|Q_t h\|_2=\|h\|_2$。在 Jensen 估计中，此为积分条件方差 $ \mathbb E_v|h(V_t)|^2-|\mathbb E_v h(V_t)|^2$ 等于零，故它对 $\mu$ 几乎每个 $v$ 为零。也就是在某个具有处处正密度的条件 Gaussian 核下，$h$ 几乎处处为同一常数；于是 $h$ 在整个实线几乎处处常值。归一化给该常数模为一，回到 $g$ 就是所求等号分类。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4　解。** 固定 $k\ne0$、固定 $s\ge0$。当 $\gamma\downarrow0$ 取 $t=s(\gamma k^2)^{-1/3}$，则 $z=\gamma t=s\gamma^{2/3}|k|^{-2/3}\to0$；指数中的 $k^2(z-2\tanh(z/2))/\gamma^2=k^2[z^3/12+O(z^5)]/\gamma^2\to s^3/12$。当 $\gamma\to\infty$ 取 $t=\gamma s/k^2$，若 $s>0$ 则 $z=\gamma^2s/k^2\to\infty$，该指数为 $s-2k^2\tanh(z/2)/\gamma^2\to s$。故范数极限分别为 $e^{-s^3/12}$、$e^{-s}$，$s=0$ 时直接为一。两个极限不属于同一个快变量区间。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5　解。** 平衡 $V_0$ 的方差为一，且与未来随机积分独立，所以位移方差是 $C_{xx}+B^2=2[t/\gamma-(1-r)/\gamma^2]$。中心高斯的特征函数立即给 (30.5)。在固定 $t,k$ 且 $\gamma\downarrow0$ 时，该方差趋 $t^2$，故密度相关趋 $e^{-k^2t^2/2}$；算子范数的指数则为 $k^2\gamma t^3/12+o(\gamma)$，范数趋一。前者只测常数速度剖面的特定矩阵元，包含速度分布引起的可逆相位错开；后者对所有初态取最坏上界，可以选择适当初始速度相位，故二者不冲突。

</div>

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1　解。** 速度生成式的条件期望把 $z$ 换成 $rz$，故每个归一化 $\mathrm{He}_n/\sqrt{n!}$ 的 $Q_t$ 本征值是 $r^n$。完整空间上常数模 $n=0$ 给范数一；零平均空间排除该模，最大剩余本征值为 $r=e^{-\gamma t}$，由 $\mathrm{He}_1(v)=v$ 达到。对 $P_t^k$，左右相位乘法是不同于速度耗散的酉因子，它们虽保持奇异值，却不一定由同一个酉变换共轭中间算子，因此不能据此读出 $P_t^k$ 的本征值。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2　解。** 置 $g=e^{i\alpha v}(v-2i\alpha)$。求导可将 $L_kg$ 化为 $e^{i\alpha v}[\gamma(0-(v-2i\alpha))-(k^2/\gamma)(v-2i\alpha)]$，即 $(-\gamma-k^2/\gamma)g$。令 $G_t=e^{ik(X_t-X_0)}g(V_t)$，因位移过程为有限变差，Itô 漂移恰为 $e^{ik(X_t-X_0)}L_kg(V_t)dt=\lambda_1G_tdt$，随机项有有限时间平方可积性。取期望得 $d\mathbb E G_t/dt=\lambda_1 \mathbb E G_t$，初值为 $g(v)$，故 $P_t^kg=e^{t\lambda_1}g$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3　解。** $|\psi_0|=1$，所以 $\|\psi_0\|^2=1$；$|\psi_1(v)|^2=v^2+4\alpha^2$，高斯速度方差一给 $\|\psi_1\|^2=1+4\alpha^2$。内积 $\langle\psi_0,\psi_1\rangle=\int(v-2i\alpha)d\mu=-2i\alpha$，通常非零。由于平移的 Hermite 仍是逐阶首项系数一的多项式，所有有限线性组合乘同一酉相位确实稠密；但是等距的 Parseval 公式需要正交归一基，这组向量缺少该条件，不能不加权直接套用。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4　解。** 由 $Q_t=Q_t^\ast$ 及 $M_c^\ast=M_{-c}$，(30.3) 两边取伴随得 $(P_t^k)^\ast=P_t^{-k}$。故右首本征向量为 $g_R=e^{i\alpha v}$，左首本征向量可取 $g_L=e^{-i\alpha v}$，两者范数均为一，内积 $\langle g_L,g_R\rangle=\int e^{2i\alpha v}d\mu=e^{-2\alpha^2}$。秩一谱投影因此为 $g_R\langle g_L,g\rangle/e^{-2\alpha^2}$，范数为 $e^{2\alpha^2}$，核对 (31.4)。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5　解。** 周期位置取归一化 Haar 测度，空间 Fourier 各块在 $L^2$ 中互相正交。整个平均为零的限制只会在 $k=0$ 块排除速度常数，其范数为 $e^{-\gamma t}$；其他各块由 (30.3) 给范数，$t>0$ 时条件方差为正，所以非零 $k$ 的最大值取在 $|k|=1$。整体范数就是
$\max(e^{-\gamma t},\exp[-(\gamma t-2\tanh(\gamma t/2))/\gamma^2])$。长时间负对数除以 $t$ 的极限为 $\min(\gamma,1/\gamma)$。弱摩擦时，非零空间波数可经相位混合很快衰减，但空间均匀而速度不平衡的模需等 $1/\gamma$ 的速度松弛；两种现象不能互相代替。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

此时输出速度是 $v(\cos\Theta+\sin\Theta)=\sqrt2v\cos(\Theta-\pi/4)$。因平移角度不改变均匀分布，在 $-\sqrt2v<y<\sqrt2v$ 上，其密度为
$$
 f(y)=\frac{1}{\pi\sqrt{2v^2-y^2}},
$$
区间外为零。它来自均匀角通过余弦映射的两个反像：各反像的 Jacobian 绝对值均为 $1/\sqrt{2v^2-y^2}$。对称性给均值零，第二矩由 $2v^2\mathbb E\cos^2\Theta=v^2$ 得到。两个原速度之和为 $2v$，但 Kac 旋转只守恒两个速度的平方和，取一个新坐标后的原点均值可以改变。该变换与一维同质量真实粒子弹性碰撞不同，所以不应强行要求速度和守恒。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

从 (32.4) 及对称性依次得
$$
 \begin{aligned}
 \mu^{(2)}&=\mathcal Q(\mu_0,\mu_0),\\
 \mu^{(3)}&=\mathcal Q(\mu_0,\mu^{(2)}),\\
 \mu^{(4)}&=\frac{2\mathcal Q(\mu_0,\mu^{(3)})
                      +\mathcal Q(\mu^{(2)},\mu^{(2)})}{3}.
 \end{aligned}
$$
用 $e^{-t}=1-t+O(t^2)$、$1-e^{-t}=t+O(t^2)$ 展开 (32.5)。从 $n\ge3$ 的所有项的总质量为 $(1-e^{-t})^2=O(t^2)$，所以余项在总变差范数也为 $O(t^2)$。由前两项得到
$$
 \mu_t=\mu_0+t[\mu^{(2)}-\mu_0]+O_{\mathrm{TV}}(t^2).
$$
因此初始导数为 $\mathcal Q(\mu_0,\mu_0)-\mu_0$，与 (32.3) 一致。这里并未把不同碰撞树的拓扑强行合并成某一个确定序列，第四项已经包含不同的拆分方式。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

初始分布的所有正偶数阶矩均为 $1$，所以 $e=1,d_4=-2,d_6=-14$。由 (32.6) 得
$$
 m_2(t)=1,\quad m_4(t)=3-2e^{-t/4},\quad
 m_6(t)=15-30e^{-t/4}+16e^{-3t/8}.
$$
在 $t=0$ 三式都为 $1$，趋无穷时分别趋于 $1,3,15$。初始导数分别为 $0,1/2,3/2$，与 $m_4'=-(m_4-3)/4$ 及 $m_6'=-(3/8)m_6+(15/8)m_4$ 代入初值一致。由于初值对称而且方程保持对称，均值也恒为零；所求这几个偶数阶矩的极限与单位方差中心高斯相同。仅凭这几个矩相等不能证明整个分布已等于高斯。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

增益分布关于零对称，一阶增益矩为零，所以 $m_1'=-m_1$，得 $\mathbb E_{\mu_t}X=be^{-t}$。二阶原点矩守恒，故
$$
 \operatorname{Var}_{\mu_t}(X)=e-b^2e^{-2t}.
$$
当 $b\neq0$ 时，其导数 $2b^2e^{-2t}>0$，严格随时间增长并趋于 $e$。初始方差非负保证 $e\ge b^2$；增长是因为平方均值逐渐减小而总的二阶原点矩保持，二者并不矛盾。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

令 $r=e^{-t}$、$q=1-r$，(32.5) 的混合权重为 $\Pr(N=n)=r q^{n-1}$（$n=1,2,\ldots$）。当 $t=0$ 时 $N=1$ 恒定；其余为几何分布。由几何级数或生成函数 $rz/(1-qz)$ 得
$$
 \mathbb E N=\frac1r=e^t,\qquad
 \operatorname{Var}(N)=\frac q{r^2}=e^{2t}-e^t.
$$
因此 $\mathbb E N^2=2e^{2t}-e^t$。用树表示中的 $\sum b_j^2=1$ 和 Cauchy–Schwarz 估计给 $\mathbb E|\sum_j b_jX_j|^4\le N^2M_4$，所以 $\int x^4\,\mu_t(dx)\le(2e^{2t}-e^t)M_4$。该粗界只证明任意有限时刻的矩有限，随时间却迅速增大。上一章证明四阶矩的计算只需要四阶初始矩有限，而无需六阶矩，精确解为 $3e^2+[m_4(0)-3e^2]e^{-t/4}$，从而实际上始终不超过 $\max(m_4(0),3e^2)$。粗的树权重估计没有用到平均碰撞角导致的高阶矩相互抵消，所以远不如精确矩方程。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

对于 $s_2>s_1>0$，在 $|\cos\theta|,|\sin\theta|$ 都位于 $(0,1)$ 的角集合上，两个因子各自随 $s$ 严格变小；例外只有零测度的有限角集合。因此对角度平均得到严格递减性。用 $\cos^2\theta+\sin^2\theta=1$ 知 $\lambda_2=1$；由 $\mathbb E\cos^4\Theta=\mathbb E\sin^4\Theta=3/8$ 知 $\lambda_4=3/4$。$\lambda_2=1$ 表示二阶距离估计没有严格收缩系数；这与模型守恒二阶原点矩一致，而非所有初始能量各异的分布都趋向同一个高斯。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

在 $\xi=0$ 展开，
$$
 \cos\xi=1-\xi^2/2+\xi^4/24+O(\xi^6),\qquad
 e^{-\xi^2/2}=1-\xi^2/2+\xi^4/8+O(\xi^6),
$$
故目标极限为 $|1/24-1/8|=1/12$。该初值四阶矩为 $1$，平衡高斯四阶矩为 $3$，由 (33.6)
$$
 d_4(\mu_t,\nu)\ge\frac1{12}e^{-t/4}.
$$
又由 (33.5) 有 $d_4(\mu_t,\nu)\le d_4(\mu,\nu)e^{-t/4}$，两个正常数乘同一个指数，体现这一距离中收敛指数的严格尖锐性。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

分别对两个独立同分布的中心高斯速度作角线性组合，条件于角度，新速度仍为中心高斯，方差为各自的 $e_i(\cos^2\Theta+\sin^2\Theta)=e_i$，所以两个不同方差的高斯都是各自的平衡解。两特征函数差在零附近为 $-(e_1-e_2)\xi^2/2+o(\xi^2)$，故除以 $|\xi|^s$ 后的绝对值在 $s>2$ 时趋于无穷。定理 33.2 针对的是具有共同二阶矩的两个概率测度，这个例子不满足其有限距离和初始假设，所以不构成矛盾。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

对 $2<s\le3$，有 $|e^{iy}-1-iy+y^2/2|\le C_s|y|^s$：在 $|y|\le1$ 时用三次 Taylor 余项，其他地方用 $2+|y|+y^2/2$ 支配。故对于具有共同均值零与共同二阶矩的概率测度，展开特征函数并相减时，常数、一阶及二阶全部消去；剩余差至多为 $C_s|\xi|^s$ 乘两者 $s$ 阶绝对矩之和，所以距离有限。不对称测度的二阶 Taylor 展开仍由相同的支配收敛得到；若二阶矩不同且均值仍相同，距离必发散。

由上一章碰撞方程，一阶矩满足 $m_1'=-m_1$，所以初始均值为零就保持为零，而二阶原点矩守恒。任意有限时间窗中的 $s$ 阶矩界由 Wild 级数保证，不依赖对称性。因此 (33.1) 的乘积差估计、Duhamel 公式及 Grönwall 的证明都可原样使用，仍得 $d_s(\mu_t,\nu_t)\le e^{-(1-\lambda_s)t}d_s(\mu_0,\nu_0)$。条件 $s\le3$ 是为了只使用到二阶的一般复指数 Taylor 展开；对称性额外消去了三次项，才使正文可以取到 $s=4$。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

由距离 (33.2) 的定义及 (33.5)，
$$
 \sup_{|\xi|\le K}|\phi_{\mu_t}(\xi)-e^{-e\xi^2/2}|
 \le K^s e^{-(1-\lambda_s)t}d_s(\mu_0,\gamma_e).
$$
在零点差恒为零，故无须排除该点。每个固定有限波数范围上均有指数的一致收敛，这足以直接用特征函数连续性定理证弱收敛。然而它的常数依赖 $K^s$，不能直接取 $K\to\infty$ 得到特征函数差在全实轴的可积上界，更不能据此交换全实轴逆 Fourier 积分的极限。此外模型容许离散初值，并不先保证每一时刻都有普通的 Lebesgue 密度。要证明密度逐点或一致收敛，需要额外的正则性或高波数衰减等假设。

</div>

## 第34章　速度扩散回到 Maxwell 分布时，相对熵为什么也按指数衰减

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

令 $r=e^{-t}$。若独立的 $X,Z$ 均服从 $\gamma_d$，则 $Y=rX+\sqrt{1-r^2}Z$ 的均值零、协方差 $I_d$，故不变。联合向量 $(X,Y)$ 的协方差块为 $I_d,I_d$ 及交叉块 $rI_d$，交换后相同，联合 Gaussian 法相同；对有界 $g,h$，$\int gP_th\,d\gamma_d=\mathbb E[g(X)h(Y)]=\int hP_tg\,d\gamma_d$。先做时间 $t$ 再做 $s$，系数为 $e^{-(t+s)}$，独立累计噪声协方差为 $e^{-2s}(1-e^{-2t})I_d+(1-e^{-2s})I_d=(1-e^{-2(s+t)})I_d$，故半群成立。对相对密度 $f$，末态测试积分为 $\int fP_th\,d\gamma_d=\int hP_tf\,d\gamma_d$，由有界截断推广到可积密度，故末态密度是 $P_tf$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

由于 $f_m\,d\gamma_d=N(m,I_d)$，有 $\mathcal H(f_m)=\mathbb E_{N(m,I_d)}[m\cdot V-|m|^2/2]=|m|^2/2$。又 $\nabla f_m=m f_m$，故 $\mathcal I(f_m)=\int |m|^2f_m\,d\gamma_d=|m|^2$，数值满足 (34.5) 等号（此无界密度并非定理 34.2 的有界初态类别，计算是直接完成的）。转移保持协方差而均值变成 $e^{-t}m$，所以熵为 $e^{-2t}|m|^2/2$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

相对于 $N(0,1)$，$N(0,r)$ 的密度比为 $r^{-1/2}\exp((1-1/r)v^2/2)$，故 $\partial_v\log f=(1-1/r)v$，相对 Fisher 信息为 $(1-1/r)^2r=(r-1)^2/r$。对 $\mathcal H_t=(r_t-1-\log r_t)/2$ 求导，用 $\dot r_t=-2(r_t-1)$，得到 $\dot{\mathcal H}_t=-(r_t-1)^2/r_t=-\mathcal I(f_t)$。设 $x=(r-1)e^{-2t}$，展开 $x-\log(1+x)=x^2/2+O(x^3)$，所以 $\mathcal H_t=(r-1)^2e^{-4t}/4+O(e^{-6t})$，若 $r=1$ 则恒零。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

充分小的 $|\varepsilon|$ 保证 $f=1+\varepsilon h$ 上下正有界且均值一。用 $(1+x)\log(1+x)=x+x^2/2+O(x^3)$，其余项由有界 $h$ 一致控制；一次项均值为零，所以 $\mathcal H(f)=\varepsilon^2\int h^2d\gamma_d/2+O(|\varepsilon|^3)$。另一方面 $\mathcal I(f)=\varepsilon^2\int|\nabla h|^2/(1+\varepsilon h)d\gamma_d=\varepsilon^2\int|\nabla h|^2d\gamma_d+O(|\varepsilon|^3)$。将两式代入 (34.5)，除以 $\varepsilon^2/2$ 再取极限，得到欲证不等式。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

以 $\gamma_{T,d}=N(0,TI_d)$ 为参考，相对密度 $f_t$ 的生成元为 $\lambda(T\Delta-v\cdot\nabla)$。对命题34.1同样的正光滑有界类别，Gaussian 分部积分给 $\frac d{dt}D(f_t\gamma_{T,d}\mid\gamma_{T,d})=-\lambda T\int|\nabla_v f_t|^2/f_t\,d\gamma_{T,d}$。用坐标 $v/\sqrt T$、时间 $\lambda t$ 应用 (34.7)，所有有限相对熵密度都以 $e^{-2\lambda t}$ 倍上界衰减。取初态 $N(m,TI_d)$，熵 $|m|^2/(2T)$，末态 $N(e^{-\lambda t}m,TI_d)$ 的熵是该值恰乘 $e^{-2\lambda t}$，故尖锐。

</div>

## 第35章　不同速度方向耦合之后，怎样找出最慢的熵收缩方向

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

若 $C$ 正交，则 $I_d-CC^{\mathsf T}=0$，输出 $Y=CX$ 是可逆确定映射，且 $C$ 保持 $\gamma_d$。若输入密度为 $f$，输出密度为 $f(C^{\mathsf T}y)$，故换元积分使熵完全相等。若 $C=0$，噪声协方差为 $I_d$，输出 $Y=Z$ 与输入无关且服从参考 Gaussian，因此熵为零。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

$C^2=0$，所以两个本征值均为零；但 $C^{\mathsf T}C=\operatorname{diag}(0,r^2)$，故 $\|C\|_{\rm op}=r$。由定理35.1最小统一熵倍率是 $r^2$ 而非零。取输入 $N(me_2,I_2)$（$m\ne0$），输出 $N(rme_1,I_2)$，两熵分别为 $m^2/2$、$r^2m^2/2$，恰好达到倍率。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

$C_t$ 对角元为 $e^{-tb_j}$，故 $\eta(t)=\max_j e^{-2tb_j}=e^{-2t\min_jb_j}$。所有正时间严格收缩当且仅当最小 $b_j>0$。若存在 $b_j=0$，该坐标没有漂移或噪声且与别的坐标不耦合，平移 Gaussian 沿此坐标给熵比一。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

由平移 Gaussian 熵公式，方向 $e_1$ 的比为 $|C_te_1|^2=1-e_1^{\mathsf T}G_te_1=1-(G_t)_{11}$。例题计算给 $1-\frac23ba^2t^3+O(t^4)$。然而最大熵比允许均值方向随 $t$ 改变，等于 $1-\lambda_{\min}(G_t)$，此处 $\lambda_{\min}(G_t)=\frac16ba^2t^3+O(t^4)$。由于 $b>0,a\ne0$，固定方向的损失三阶系数是最坏损失系数四倍，故不能代替统一最坏比。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

矩阵指数半群及范数的次乘性给 $\eta(t+s)\le\eta(t)\eta(s)$，并且 $\eta(s)\le1$。写 $t=nt_0+s$，$n=\lfloor t/t_0\rfloor$、$0\le s<t_0$，则 $\eta(t)\le\rho^n\le\rho^{t/t_0-1}=\rho^{-1}e^{(\log\rho)t/t_0}$。$\rho>0$ 来自矩阵指数可逆；$\rho<1$ 来自严格收缩判据。所得指数界前置因子 $\rho^{-1}>1$，在 $t=0$ 附近并不要求真正的初始负斜率，因此与 (35.9) 的三阶最小损失相容。

</div>


## 第36章　Gaussian 扩散不仅让范数变小，还能让函数具有更高阶的可积性

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

当 $r\equiv p$ 时 $r'=0$，(36.3) 化为
$$
 \frac d{dt}\log\|P_tf\|_p
 =-\frac{p-1}{\int (P_tf)^pd\gamma_d}
         \int (P_tf)^{p-2}|\nabla P_tf|^2d\gamma_d\le0 .
$$
这对引理中的正光滑函数严格成立；一般函数的普通 $L^p$ 收缩由 (36.1) 的 Jensen 不等式已经得到。无需求解随时间变化指数，也没有使用对数 Sobolev 上界。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$p-1=1/2,q-1=4$，故临界条件 $e^{2t}\ge8$，最短 $t_*=(\log8)/2$。在 $t=t_*/2$ 时 $e^{2t}=\sqrt8<8$，故由 (36.8) 取 $f_a(v)=e^{a\cdot v}$ 且 $|a|\to\infty$，范数比的指数二次系数为 $(4e^{-2t}-1/2)/2>0$，无界。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

在 $p=2,q=3$ 时 (36.8) 为
$$
 \frac{\|P_tf\|_3}{\|f\|_2}
   =\exp\left(\frac{a^2}{2}(2e^{-2t}-1)\right).
$$
对于 $a\ne0$，当且仅当 $2e^{-2t}=1$ 取等号，即 $t=(\log2)/2$。更短的时间下指数系数为正，放大 $|a|$ 使比值趋无穷；更长时则该指数函数的比值小于一（常数函数仍取等号）。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

取 $r(s)=1+e^{2s}$，则 $r(0)=2,r'(0)=2$，$A(0)=\int f^2d\gamma_d$。临界超收缩断言 $N(s)\le N(0)$，所以 $N'(0+)\le0$。代入 (36.3)，
$$
 N'(0+)=\frac{\operatorname{Ent}_\gamma(f^2)}{2A(0)}
             -\frac{\int|\nabla f|^2d\gamma_d}{A(0)}\le0.
$$
乘 $2A(0)>0$ 得对数 Sobolev 不等式，常数 $2$ 来自熵项系数 $r'/r^2=1/2$ 与耗散项系数 $r-1=1$ 的比，而不是任意归一化。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

令$v'=v/\sqrt T$，则 $N(0,TI_d)$ 的 $L^p$ 范数与 $v'$ 上标准 Gaussian 的对应范数相同，时间变量为 $s=\lambda t=2t$。所以门槛为 $10-1\le(2-1)e^{4t}$，最短时间 $t=(\log9)/4=(\log3)/2$。坐标缩放保持所比较的两个范数，故任意正温度参数都不改变实际时间门槛。

</div>

## 第37章　各向异性的 Gaussian 通道把函数送进多高阶的可积空间

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

最大奇异值为 $r=1/2$，条件 $(q-1)/4\le1$，故最大 $q=5$。若 $q>5$，取 $f_a(x)=e^{a x_1}$、$a\in\mathbb R$，因 $Ce_1=e_1/2$，(37.4) 的比值为 $\exp\{\frac{a^2}{2}[(q-1)/4-1]\}$。括号严格正，故 $|a|\to\infty$ 时无界。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

一次转移的最大奇异值为 $1/2$，故 $2\le q\le5$ 时 $L^2\to L^q$ 范数为一，$q>5$ 无界。两次转移的矩阵 $C^2=0$，算子成为全局平均，对所有有限 $q\ge2$ 均有范数一的界。如果仅使用两步范数乘积 $1/4$，会给出 $q\le17$ 的充分范围，却不能看出实际范围包含全部有限 $q$。精确门槛取决于组合矩阵的奇异值而非逐步最坏方向的简单相乘。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

三个标准基向量为 $h_{(2,0)}=\mathrm H_2(x_1)/\sqrt2$、$h_{(1,1)}=x_1x_2$、$h_{(0,2)}=\mathrm H_2(x_2)/\sqrt2$。对应乘子分别为 $(1/2)^2=1/4$、$(1/2)(1/4)=1/8$、$(1/4)^2=1/16$。最大乘子 $1/4=r^2$，取第一向量即可达等号，说明消去低于第2阶的空间上的 $L^2$ 精确收缩常数为 $1/4$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

给定正交条件意味着零阶、第一阶均为零，故可取 $m=2$。$r\sqrt{q-1}=(1/4)\cdot2=1/2\le1$，所以 (37.7) 给
$\|T_C f\|_5\le(1/2)^2\|f\|_2=\tfrac14\|f\|_2$。
而二阶的精确统一常数由 (37.6) 为 $r^2=1/16$。由于 $L^5$ 范数较强，得到较大的允许常数是相容的；本题没有证明 $L^5$ 常数 $1/4$ 也能完全达到。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

$C_t=\operatorname{diag}(e^{-t},e^{-3t})$，最大奇异值 $r(t)=e^{-t}$。取 $p=3/2,q=5$，条件 $4e^{-2t}\le1/2$，故最短 $t=(\log8)/2$。对于 $L^2$ 初态并已消去低于第3阶的分量，应用 (37.7) 的条件是 $2e^{-t}\le1$，即 $t\ge\log2$。在此条件下
$$
 \|T_{C_t}f\|_5\le (2e^{-t})^3\|f\|_2=8e^{-3t}\|f\|_2.
$$
两种最短时间不同，因为原初态指数和所求输出估计不同；前一项不依赖任何低阶消去。

</div>


## 第三十八章习题解答

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

一维协方差为 $\sigma_i^2$，所以 $W_2^2=(m_0-m_1)^2+(\sigma_0-\sigma_1)^2$。最优映射为 $Y=m_1+(\sigma_1/\sigma_0)(X-m_0)$。路径标准差为 $(1-s)\sigma_0+s\sigma_1$，均值为 $(1-s)m_0+sm_1$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

两个矩阵对角、可交换，(38.4) 给 $W_2^2=(1-2)^2+(3-1)^2=5$。最优映射矩阵是 $\operatorname{diag}(2,1/3)$，它把每个坐标的标准差从 $1,3$ 分别换为 $2,1$，且由 (38.5) 直接得到。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

第二边际为点质量时 $Y=m$ 几乎必然，所以任何耦合均给相同代价
$$
 \mathbb E|X-m|^2=\operatorname{tr}\Sigma+|m|^2,
$$
使用 $\mathbb EX=0$。当定理38.1 的 $\Sigma_1=0$，矩阵平方根交叉项消失，公式恰一致。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

标准差从一线性变为三，故中点标准差为二、方差为四。直接线性平均协方差的中点方差是 $(1+9)/2=5$，与等速运输路径不同。由一维公式，两端距离为二，等速路径中点到两端的距离均为一；方差为五的中点标准差 $\sqrt5$，距两端分别为 $\sqrt5-1$、$3-\sqrt5$，并非等速中点。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

$A$ 对称正定、$A\Sigma_0A=\Sigma_1$，所以 $A^{-1}$ 对称正定且 $A^{-1}\Sigma_1A^{-1}=\Sigma_0$。运输代价对交换耦合的两端不变，(38.6) 的逆映射是反向问题的最优耦合。反向问题两协方差均正定，由唯一性，定理38.2 给的反向矩阵正是 $A^{-1}$。

</div>

## 第三十九章习题解答

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

对角 $C$ 的最大奇异值为 $3/4$，故精确倍率为 $3/4$。例如取 $\mu=N(0,I_2)$、$\nu=N(e_2,I_2)$，输入互为平移 $e_2$、距离一。输出互为平移 $Ce_2=(3/4)e_2$，故输出距离 $3/4$。共同噪声可以是任意固定且有有限二阶矩的概率。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

线性转移给 $C_t=e^{-bt}$、$Q_t=1-e^{-2bt}$。所以 $m_t=e^{-bt}m$、$\sigma_t^2=e^{-2bt}\sigma^2+1-e^{-2bt}=1+e^{-2bt}(\sigma^2-1)$。一维运输公式给
$$
 W_2^2=e^{-2bt}m^2+
 [\sqrt{1+e^{-2bt}(\sigma^2-1)}-1]^2 .
$$
当 $\sigma=1,m\ne0$ 时，距离倍率恰为 $e^{-bt}$，核对统一系数。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

$e^{-sB}$ 对角，故 $P=\operatorname{diag}(1/(2b_1),1/(2b_2))$，$\lambda_{\max}(P)=1/(2\min b_i)$。指数系数 $1/(2\lambda_{\max}P)=\min b_i$，正是真正的慢方向衰减率。因为 $P$ 与 $C_t$ 交换，加权精确倍率仍是 $e^{-t\min b_i}$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

$b=3$ 给 $P=\begin{pmatrix}1/2&-3/4\\-3/4&11/4\end{pmatrix}$。矩阵乘法得 $B^{\mathsf T}P+PB=I$，且行列式 $13/16>0$，所以是 Lyapunov 正解。对 $x=(1,-1)/\sqrt2$，
$$
 \left.\frac d{dt}|e^{-tB}x|^2\right|_{0}
 =-x^{\mathsf T}(B+B^{\mathsf T})x=1,
 \qquad
 \left.\frac d{dt}|e^{-tB}x|_P^2\right|_0=-|x|^2=-1 .
$$
两个平方距离的初始变化方向正好相反，表明选度量的重要性。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

$\lambda=4$ 时 $W_2^2=(2-1)^2=1$，$2D=4-1-\log4=3-2\log2$，两者差 $2-2\log2>0$。若 $\lambda\downarrow0$，$W_2^2=(\sqrt\lambda-1)^2\to1$，而 $2D=\lambda-1-\log\lambda\to\infty$。因此不存在对全部这类正定 Gaussian 的有限常数 $c$ 使 $D\le cW_2^2$。

</div>


## 第四十章习题解答

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

平移量二，密度比为 $f(y)=e^{2y-2}$，在目标律下期望 $y=2$，所以 $D=2\cdot2-2=2$。平移耦合给距离平方至多四，任意耦合的差均值二，Jensen 给下界四，因此 $W_2^2=4=2D$，常数二达到。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

该分位数映射把标准 Gaussian 推为方差 $\lambda$ 的 Gaussian，$T'=\sqrt\lambda$。由 (40.5) 积分得到 $D=(\lambda-1)/2-\log\sqrt\lambda=(\lambda-1-\log\lambda)/2$。右侧 (40.7) 的代价项为 $(\sqrt\lambda-1)^2/2$，余项为 $\sqrt\lambda-1-\log\sqrt\lambda$，相加后正好为 $(\lambda-1-\log\lambda)/2$。虽然此目标在 $\lambda\ne1$ 时未必具备第40.2节的密度比双侧有界假设，但这一具体映射的各积分直接可算，公式的代数核查仍严格有效。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

函数 $H(z)=z-1-\log z$ 的导数为 $1-1/z$，当 $0<z<1$ 负、当 $z>1$ 正，在 $z=1$ 唯一达到最小值零。所以余项被积函数始终非负。若其积分为零，则 $H(T')=0$ 几乎处处，故 $T'=1$ 几乎处处；在第40.2节的光滑映射类中导数连续而 Gaussian 密度处处正，因此 $T'=1$ 处处成立，积分得 $T(x)=x+c$。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

取截断 $g_N(x)=\min(x^2/4,N)$ 以合法使用 (40.8)。右侧至多 $D+\log\sqrt2=D+(\log2)/2$。令 $N\to\infty$ 用单调收敛得 $\tfrac14\int x^2d\mu\le D+(\log2)/2$，故

$$
 \int x^2\,d\mu\le4D(\mu\Vert\gamma)+2\log2 .
$$

这也独立确认有限熵蕴含有限二阶矩；这里不是二阶矩最优界。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

记共同密度 $h=\min(f,g)$、剩余密度 $r=f-h,s=g-h$，二者剩余质量同为 $a=1-\int h\,d\gamma$。若 $a=0$，测度相同，结论直接成立。否则构造耦合：以质量 $\int h$ 在对角线上按 $h$ 分布，剩余质量 $a$ 用边际密度 $r/a$ 与 $s/a$ 的独立耦合。对角部分成本零；剩余部分成本由 $|x-y|^2\le2x^2+2y^2$ 给至多 $2\int x^2r\,d\gamma+2\int x^2s\,d\gamma=2\int x^2|f-g|d\gamma$。取最优成本不超过该耦合成本即得结论。

</div>

## 第四十一章习题解答

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

$\|c\|^2=1+4+9=14$。标准 Gaussian 的平移熵为 $\|c\|^2/2=7$；平移耦合及 Jensen 的下界给 $W_2^2=14$，故 (41.4) 取等。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

最大协方差特征值为四，所以 (41.6) 的系数为八。选择平移 $c=(0,2)$，目标 $N(c,\Sigma)$。相对熵为 $c^{\mathsf T}\Sigma^{-1}c/2=(4/4)/2=1/2$（也可白化后用标准平移公式）；普通距离平方为 $\|c\|^2=4$，右边 $8(1/2)=4$，达到系数。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

对于独立目标，第二坐标条件律与第一坐标取值无关，等于 $\mu_2$。所以 (41.1) 给
$D(\mu\Vert\gamma_2)=D(\mu_1\Vert\gamma)+D(\mu_2\Vert\gamma)$。选两个独立均匀变量，分别分位数耦合每个目标坐标与标准 Gaussian 坐标。两目标边际独立、参考也独立，因此是合法全维耦合，成本为两个一维成本之和。所以直接将上一章的两项分位数代价上界相加，即得到全维运输—熵界。对乘积目标，不会产生额外的相关条件项；无需在此额外证明选出的耦合是否最优。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

令 $L=2,\lambda=1/2$，指数矩界为 $\exp((1/2)^2\cdot 2^2/2)=e^{1/2}$。阈值 $t=6$ 的双尾界为 $2\exp(-6^2/(2\cdot2^2))=2e^{-9/2}$。前一个控制指数期望，后一个由正负两侧 Markov 界求和得到。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

反三角不等式给 $|\|x\|-\|y\||\le\|x-y\|$，故 $L=1$。由第41.5节方差界得 $\operatorname{Var}(\|X\|)\le1$；取 $t=2$ 的一侧尾界为 $e^{-2}$。这些都是统一上界，不依赖 $d$，因为乘积 Gaussian 运输—熵定理的常数二无维数损失，而范数函数的 Lipschitz 常数也不随 $d$ 改变。这不意味着 $\mathbb E\|X\|$ 与维数无关。

</div>


## 第四十二章习题解答

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

共同分位数是均匀变量 $U$ 的非减函数，因此超过指定阈值的事件为 $U$ 的一个上区间（端点是否包含不影响均匀概率）。任何两个这种上区间按包含关系嵌套，其交集就是长度较短的那个，概率等于各自概率的最小值。对任意其他耦合，交集概率都不超过任一边缘概率；故这达到了共同乘积积分的逐项上界。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

标准 Gaussian 分位数经正仿射映射后仍保持顺序，故 $T(x)=c+\sigma x$。普通导数 $t=\sigma>0$，奇异导数为零。因此 (42.8) 给缺口 $D-W_2^2/2=\sigma-1-\log\sigma$，非负且当 $\sigma=1$ 恰为零。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

目标密度在两个区间各为 $1/2$，各有质量 $1/2$。若 $u=\Phi(x)<1/2$，分位数为 $-2+2u$，位于第一段；若 $u>1/2$，分位数为 $1+2(u-1/2)=2u$，位于第二段。左极限 $-1$，右极限 $1$，跳跃量二；普通导数在两端开半轴上均为 $2\varphi$，其余奇异贡献仅为 $2\delta_0$，故 (42.8) 的奇异项为 $2\varphi(0)=2/\sqrt{2\pi}$。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

对每个整数 $R\ge1$，$\varphi$ 在 $[-R,R]$ 上严格正且连续，最小值 $c_R>0$。于是 $0=\int\varphi\,d\eta\ge c_R\eta([-R,R])$，故每个紧区间的 $\eta$ 质量为零。由测度从下连续性得全实轴质量为零，从而 $\eta=0$。等号时仅知 $\int\varphi\,dD^sT=0$，用此事实才能排除奇异导数，并由 $DT=dx$ 得平移结构。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

密度比为 $e^{cy-c^2/2}$，目标均值为 $c$，所以 $D=\int(cy-c^2/2)\,d\mu=c^2/2$。耦合 $Y=X+c$ 给 $W_2^2\le c^2$；任意耦合均满足 $\mathbb E(Y-X)=c$，Jensen 给 $\mathbb E(Y-X)^2\ge c^2$，故 $W_2^2=c^2=2D$。

</div>

## 第四十三章习题解答

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

$C_{\rm tri}$ 是某份合法全维耦合的平方代价，$W_2^2$ 为所有耦合代价的下确界，故 $C_{\rm tri}-W_2^2\ge0$。各条件亏损积分由一维不等式非负，若其与最后非负项之和为零，每个条件亏损积分必须零；非负可测函数积分零迫使该函数对相应历史分布几乎处处为零。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

$Y_1=X_1$ 为标准 Gaussian，给定 $Y_1=y$，有 $Y_2\sim N(ay,1)$，均属于一维平移族。然而 $Y_2$ 的边缘方差为 $1+a^2>1$，双部态不可能是 $N(c,I_2)$。根据定理43.1，全维不等式因此严格。这个例子也显示固定顺序的条件平移条件不能单独保证全维等号。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

将坐标 $i$ 放在首位时，第一项的条件律就是其无条件边缘，标准参考与距离对排列不变，等号迫使这一边缘为方差一的 Gaussian。对所有 $i$ 重复便得到每个边缘方差一。再固定一个次序，条件方差也为一，全方差公式即 $1=1+\operatorname{Var}(\mathbb E[Y_j\mid Y_{<j}])$，迫使条件均值为常数。而条件律已是 Gaussian 平移，所以它不再依赖历史，得到乘积平移族。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

相对熵为 $D=\tfrac12(a^2/4+b^2)$（由平移密度比）。普通距离平方为 $a^2+b^2$，由恒定平移耦合与 Jensen 不等式得到。最大特征值 $\lambda_{\max}=4$，普通不等式的右端 $2\lambda_{\max}D=a^2+4b^2$，故等号恰当 $b=0$，即平移沿 $\Sigma$ 的最大本征空间。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

加权距离的平方代价使用 $\Sigma^{-1}=I_d/3$，所以 $W_{2,\Sigma^{-1}}^2=W_2^2/3$。加权不等式常数为二，而普通距离为 $W_2^2\le6D$，锐常数六。此时最大本征空间为全空间，任意平移 $c$ 的普通距离平方 $\|c\|^2$ 等于 $6D$；加权距离平方 $\|c\|^2/3$ 同时等于 $2D$，两者均取等。

</div>
