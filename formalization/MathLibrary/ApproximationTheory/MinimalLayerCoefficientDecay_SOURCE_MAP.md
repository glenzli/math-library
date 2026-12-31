# Approximation theory — Ch.75 actual coefficient decay and summability, complete Exercise2

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete source50–56, paired exercise2 114–118, solution4202–4218.

- 50–56 theorem h-be56815e506a3f3d: 真实kCoeff d t的有限二项式系数，固定d>0，各项binom(d−1,k)≤2^(d−1)，内binom(t−k+d−1,d−1)≤d^(d−1)(1+t)^(d−1)，2^k≤2^(d−1)，至多d项；显式正常数C_d，原真实|c_dt|≤C_d(1+t)^(d−1)2^(−t)；真实Σ|c|与Σ2^t c²都Summable。 使用前面已验完整有限系数公式，真实组合计数和指数移位、逐项abs上界及有限项计数；平方上界2^t c²≤C_d²(1+t)^(2(d−1))2^(−t)，标准多项式乘几何级数Summable和正项比较，含d=1。只计50–56。
- 114–118 exercise h-cae4ade5186e8458: 完整配答2：真实最小层点权重、真实归一有限累积权重c_{d,t}、V^d的系数累计和与实际形式C_d(z)=(1−z)^(d−1)/(1−z/2)^d，有限二项式卷积和、真实指数衰减与可和性。 严格联结已验实际最小层合并权重和真实形式幂级数系数、有限式，以上真实C_d衰减，完整对应114–118及配答4202–4218。
