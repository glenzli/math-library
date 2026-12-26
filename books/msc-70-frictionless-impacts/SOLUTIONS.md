# 习题解答

## 第一章

<div data-mb-solution="frictionless-impact-01-identical-answer" data-mb-for="frictionless-impact-01-identical">

**1.1** 此时 $g^-=1-3=-2$、$k=1+1=2$。当 $e=1$ 时，$j=2$ 牛顿·秒，两个速度为 $3-2=1$、$1+2=3$ 米每秒，动能不变。$e=0$ 时，$j=1$ 牛顿·秒，两个速度均为 $2$ 米每秒；动能从 $(9+1)/2=5$ 焦耳变为 $(4+4)/2=4$ 焦耳，增量为 $-1$ 焦耳。

</div>

<div data-mb-solution="frictionless-impact-01-angular-answer" data-mb-for="frictionless-impact-01-angular">

**1.2** $A$ 的线动量增量为 $(-12/5,0)$，其对原点的矩即 $(-2,1)\times(-12/5,0)=12/5$。其自转角动量增量为 $2(-6/5)=-12/5$。$B$ 受到 $(12/5,0)$ 的线冲量，而其质心纵坐标为零，因此轨道矩为零；力臂也与法向平行，自转增量为零。总角动量增量恰为零。本例中两刚体各自对接触点所在原点的角动量都不变，因为冲量就在该点施加。

</div>

<div data-mb-solution="frictionless-impact-01-spin-drives-answer" data-mb-for="frictionless-impact-01-spin-drives">

**1.3** 当质心均静止时，$g^-=-\omega_A^-(r_A\times n)=-1<0$，故仍在接近。惯性几何不变，$k=5/4$；取 $e=0$ 得 $j=4/5$ 牛顿·秒。$A$ 碰后横向速度为 $-(4/5)/2=-2/5$，角速度为 $1-(4/5)/2=3/5$。其接触点横向速度为 $-2/5+3/5=1/5$。$B$ 的碰后横向速度是 $(4/5)/4=1/5$，且无自转，故碰后法向相对速度确为零。

</div>

<div data-mb-solution="frictionless-impact-01-outgoing-answer" data-mb-for="frictionless-impact-01-outgoing">

**1.4** 代数上得到 $j=-(1+e)g^-/k$。若 $g^->0$，则因 $k>0$ 且 $1+e>0$，冲量必为负，与接触只能推开矛盾，故不应在这个情形使用恢复条件。若 $g^-=0$，公式给 $j=0$，碰后也为零；这与本册的无其他瞬时冲量模型相容。

</div>

<div data-mb-solution="frictionless-impact-01-inertia-answer" data-mb-for="frictionless-impact-01-inertia">

**1.5** $g^-$ 由运动学给出，其式只含位置、法向和碰前速度，不含 $I_A$。由于 $(r_A\times n)^2>0$，增加 $I_A$ 使 $k$ 严格变小。冲量大小 $(1+e)(-g^-)/k$ 因而严格变大；当 $e<1$ 时，能量损失 $(1-e^2)(g^-)^2/(2k)$ 也严格变大。比较固定的是速度而不是角动量；若固定角动量，改变 $I_A$ 也会改变初始角速度。

</div>

## 第二章

<div data-mb-solution="frictionless-impact-02-mass-metric-answer" data-mb-for="frictionless-impact-02-mass-metric">

**2.1** $u^-=(2,-1)$ 不可行。取共同速度 $s$ 时，动量不变给 $3s=2\cdot2+1(-1)=3$，所以 $s=1$。按 $D=(-1,1)$，广义动量增量为 $(2(1-2),1(1+1))=(-2,2)$，恰为 $D^{\mathsf T}j$、$j=2$ 牛顿·秒。碰后分离速度为零，互补关系成立，唯一性由定理保证。动能损失为 $\tfrac12(2\cdot1^2+1\cdot2^2)=3$ 焦耳。

</div>

<div data-mb-solution="frictionless-impact-02-already-feasible-answer" data-mb-for="frictionless-impact-02-already-feasible">

**2.2** 设 $u^+=u^-$、$j=0$，广义动量增量为零，速度可行且满足互补。因为目标在 $w=u^-$ 处取到零，惯性范数正定保证任何不同的 $w$ 都会得到严格正值，故所有解的速度相同。冲量仍须满足 $D^{\mathsf T}j=0$ 并只可能支撑在 $(Du^-)_i=0$ 的行；这并不排除活跃行的非负线性关系，例如两行互为相反且都具有零法向速度。

</div>

<div data-mb-solution="frictionless-impact-02-duplicated-answer" data-mb-for="frictionless-impact-02-duplicated">

**2.3** 两行给的可行条件都是 $u_1^+\le u_2^+$。取 $u^+=(1,1)$，则广义动量增量为 $(-1,1)$，要求 $j_1+j_2=1$。故所有非负冲量为 $(s,1-s)$ 牛顿·秒，其中 $0\le s\le1$。它们在这个速度下都满足互补性。唯一的是合并后的同一物理接触冲量 $1$ 牛顿·秒；两行的分摊只是重复坐标。

</div>

<div data-mb-solution="frictionless-impact-02-three-slack-answer" data-mb-for="frictionless-impact-02-three-slack">

**2.4** 左两车取共同速度 $3/2$、右车保持 $2$，即 $u^+=(3/2,3/2,2)^{\mathsf T}$，碰后法向速度分别为 $0,1/2$。取 $j=(3/2,0)^{\mathsf T}$，恰有 $D^{\mathsf T}j=(-3/2,3/2,0)^{\mathsf T}=u^+-u^-$，且互补关系成立；右侧的正分离速度确实迫使右冲量为零。动能差为 $-\tfrac12((3/2)^2+(3/2)^2)=-9/4$ 焦耳。

</div>

<div data-mb-solution="frictionless-impact-02-conservation-answer" data-mb-for="frictionless-impact-02-conservation">

**2.5** 用 $h$ 左乘跳跃式，得到 $h^{\mathsf T}M(u^+-u^-)=(Dh)^{\mathsf T}j=0$。滑车间的行都是某两辆车的速度差，故取 $h$ 为全体分量等于 $1$ 的列，有 $Dh=0$，相应的惯性配对是 $\sum_i m_i u_i$。若加固定挡块，其接触行只读一辆车的有符号速度；同一个 $h$ 在该行读数为 $1$ 或 $-1$，不再处于 $D$ 的核。挡块可以对所选滑车系统提供外冲量，不能无条件保证滑车的总纵向动量。

</div>
