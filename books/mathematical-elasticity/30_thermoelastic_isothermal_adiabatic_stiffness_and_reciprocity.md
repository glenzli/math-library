# 第三十章　同一根杆，为什么等温拉伸与绝热拉伸的刚度不同

对一根有热膨胀的杆，拉伸既改变应变，也可能改变温度。若在恒温装置里缓慢加载，温度变化会被环境带走；若过程完全可逆且没有热交换，则应变改变时温度往往也要跟着变，才能保持熵不变。两种导数测的是同一材料的不同约束。只用一个二次自由能就能算出各自的刚度，还能和两种热容量对照，核验这不是增加了两套彼此独立的材料常数。

## 30.1　先固定自由能，再选择实验约束

取参考绝对温度 $T_0>0$，记温度扰动 $\theta=T-T_0$、一维小应变 $e$。只保留参考态的二次项，以单位体积的 Helmholtz 自由能增量写作
$$
 \psi(e,\theta)=\frac12 E_Te^2-b e\theta-\frac{c_e}{2T_0}\theta^2 ,
                    \qquad E_T>0,\ c_e>0 .
\tag{30.1}
$$
$b$ 为热耦合常数，可正可负；参考态的常量和线性项不改变增量的线性响应。应力和熵增量取
$$
      \sigma=\partial_e\psi=E_T e-b\theta,\qquad
      s=-\partial_\theta\psi=b e+\frac{c_e}{T_0}\theta .
\tag{30.2}
$$
因此 $E_T=(\partial\sigma/\partial e)_T$，$c_e=T_0(\partial s/\partial T)_e$。自由能关于应变是凸的，而关于温度是凹的；后一个符号正与热容量为正相一致。两个交叉系数满足
$$
                  (\partial_\theta\sigma)_e=-(\partial_es)_\theta=-b.
$$

**命题 30.1（两种刚度与两种热容量的互易）。** 记等熵刚度为 $E_S$、固定应力热容量为 $c_\sigma$。则
$$
     E_S=E_T+\frac{T_0b^2}{c_e},\qquad
     c_\sigma=c_e+\frac{T_0b^2}{E_T},\qquad
                         \frac{E_S}{E_T}=\frac{c_\sigma}{c_e}.
\tag{30.3}
$$

**证明。** 固定熵时 $d\theta=-(T_0b/c_e)\,de$，代回应力微分得到 $E_S$。另一次实验固定应力，此时 $de=(b/E_T)\,d\theta$，代入熵微分并乘 $T_0$，得到 $c_\sigma$。将两个等式分别除以 $E_T,c_e$ 即得同一倍率。$\square$

在 $b>0$ 的常见情形，绝热可逆的小压缩使温度上升；由 $\sigma=E_Te-b\theta$，这使压缩时的应力绝对值进一步增加。无论 $b$ 的符号怎样，刚度增加项总是非负。若用同一线性细杆模型 $\rho_m u_{tt}=\partial_x(Eu_x)$ 比较两个理想约束，波速为 $\sqrt{E/\rho_m}$；但真实的温度可部分扩散，不能仅凭波是动态的就认定任何频率都等熵。

## 30.2　多分量的刚度改变量是一个秩一项

用 $\varepsilon\in\mathbb R^n$ 表示小应变坐标（配对用已选的欧氏内积），$\mathsf C_T$ 为对称正定等温刚度，热耦合为向量 $b$。把 (30.1) 的应变项换成 $\varepsilon^{\mathsf T}\mathsf C_T\varepsilon/2$ 和 $-\theta b^{\mathsf T}\varepsilon$。与上一节相同的消元给
$$
   \mathsf C_S=\mathsf C_T+\frac{T_0}{c_\varepsilon}bb^{\mathsf T},
       \qquad c_\sigma=c_\varepsilon+T_0 b^{\mathsf T}\mathsf C_T^{-1}b .
\tag{30.4}
$$
沿应变方向 $v$ 的刚度二次型只增加 $(T_0/c_\varepsilon)(b^{\mathsf T}v)^2$；$b$ 正交的应变方向一阶不改变熵，所以不需要额外温度响应。这个结论并不是每一个特征刚度都要乘同一个比例。

**命题 30.2（多分量互易表现为行列式倍率）。** 在 $\mathsf C_T$ 正定、$c_\varepsilon>0$ 时，
$$
             \frac{\det\mathsf C_S}{\det\mathsf C_T}
                              =\frac{c_\sigma}{c_\varepsilon}.
\tag{30.5}
$$

**证明。** 令 $w=\mathsf C_T^{-1/2}b$。将 (30.4) 左右乘 $\mathsf C_T^{-1/2}$ 后得到 $I+(T_0/c_\varepsilon)ww^{\mathsf T}$。若 $w\ne0$，它沿 $w$ 的倍率为 $1+(T_0/c_\varepsilon)|w|^2$，其余倍率全为一；若 $w=0$ 则全为一。取行列式得到 (30.5)。$\square$

这里的等熵约束描述可逆、绝热的小变化，不把实际导热过程替换成无耗散模型。下一章会通过温度扩散给出等温与等熵之间的连续过渡。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　用一组数核对同一个倍率。** 取 $E_T=10,b=2,c_e=4,T_0=1$。求 $E_S,c_\sigma$、零应力下的局部热膨胀系数 $de/d\theta$，并核对 (30.3) 的倍率。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　压缩时的温度符号。** 在 $b>0$ 时对材料作一个 $de<0$ 的可逆等熵压缩。求 $d\theta$ 与等温应力增量之差，解释哪一个应力增量更负。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　两个应变方向的耦合。** 取 $\mathsf C_T=\operatorname{diag}(2,6)$、$b=(1,-2)^{\mathsf T}$、$T_0=1,c_\varepsilon=4$。求 $\mathsf C_S,c_\sigma$，核对行列式倍率，并给一个刚度不变的非零方向。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　矩阵有增量，不代表每个方向都增加。** 从 (30.4) 判断某个方向上的刚度不变的充要条件，再说明两矩阵完全相等的充要条件。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　交叉系数的符号能否独立选择。** 若一组线性测量声称 $(\partial_\theta\sigma)_e=-3$，但 $(\partial_e s)_\theta=-3$，判断它们能否来自同一个光滑 Helmholtz 自由能。给出必要的符号关系。

</div>

[查看本章题解](SOLUTIONS.md#第三十章)
