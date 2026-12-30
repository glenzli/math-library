# Approximation theory — Ch.70 actual tensor grid alias and product error

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent source lines29–49 and exercise2 lines125–129, paired answer3803–3813. Real grid, exact multi-dimensional aliasing and deterministic point-noise error. Lines51–59 are not counted. No shared entry change.

- 29–49 theorem h-39d28a79b28cb6a7: 真实有限张量网格采样均值，按各坐标单位根正交及有限和与绝对收敛级数交换，得到全部坐标整除的精确混叠重索引；删除全零频率的乘积误差界和确定性噪声加 δ。 精确 Fin d→Fin (N i) 网格、正整数点数、严格从原 uCoeff 和 vSeries 出发；真实无条件 tsum 重索引和非零主控，实质噪声逐点界。仅独立29–49，51–59简化指数及显式二项常数另批。
- 125–129 exercise h-26b86d00709b584f: 完整配对：真实逐坐标正交、精确张量混叠、删除全零项的乘积上界、加确定性点噪声 δ。 配答所有主结论由同一原 Fourier 系数、周期解析类别和真实张量数据函数得出，无额外假设。
